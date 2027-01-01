module

public import HeatProof.InternalZero

/-!
# Compactness of distributed linear responses
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {T s M R : ℝ} {x a : H g} {y z w : Path g}
    {X : ℕ → H g} {W Y : ℕ → Path g}
    {B : ℕ → L2time 0 T (H g)} {b : L2time 0 T (H g)}

namespace LinearHeat

theorem nonexpansive (hy : LinearHeat T x w y) (hz : LinearHeat T a w z)
    (hg : Allowed g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (y t) (z t) ≤ dist x a := by
  have h := hy.sub hz
  rw [sub_self] at h
  simpa only [Pi.sub_apply,dist_zero_right,dist_eq_norm,sub_zero] using
    (h.free hg).nonexpansive ((Steady.zero (pure_model hg)).heat hg hy.nonneg) (pure_model hg) ht

theorem regular_subseq {d : ℕ → ℝ} {he : ∀ k, 0 < d k} {hg : Allowed g}
    (hy : ∀ k, RegularPath (pure_model hg) (he k) T x (W k) (Y k))
    (h1 : ∀ k, d k ≤ 1) (hq : Tendsto d atTop (𝓝 0)) (hw : MemLp w 2 (dt 0 T))
    (hb : ∀ k, ⇑(B k) =ᵐ[dt 0 T] W k) (hB : WeakLimit B (hw.toLp w)) :
    ∃ z : Path g, LinearHeat T x w z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 T) := by
  obtain ⟨C,hC⟩ := class_bound hB hb
  obtain ⟨z,hz,σ,hσ,hl⟩ := regular_compact hy h1 hq hC
  refine ⟨z,⟨(hy 0).nonneg,hw,hz,?_,fun s hs ht => linear_balance_iff.mp ?_⟩,σ,hσ,hl⟩
  · exact tendsto_nhds_unique (hl.tendsto_at (left_mem_Icc.mpr (hy 0).nonneg))
      (tendsto_const_nhds.congr fun n => (hy (σ n)).initial.symm)
  exact regular_balance (W := W ∘ σ) (he := fun n => he (σ n))
    (fun n => hy _) (fun n => h1 _) (hq.comp hσ.tendsto_atTop) hz hw hl
    (fun n => hb (σ n)) (hB.subseq hσ) hs ht.le

theorem mesh (hg : Allowed g) (ht : 0 ≤ T) (x : H g) (hw : MemLp w 2 (dt 0 T)) :
    ∃ z, LinearHeat T x w z ∧ ∃ (y : ℕ → Path g) (σ : ℕ → ℕ),
      (∀ n, RegularPath (pure_model hg) (Interpolation.mesh_pos n) T x w (y n)) ∧
      StrictMono σ ∧ TendstoUniformlyOn (y ∘ σ) z atTop (Icc 0 T) := by
  choose y hy using fun n => regular_exists (pure_model hg) (Interpolation.mesh_pos n) ht x hw
  have hm (n : ℕ) : Interpolation.mesh n ≤ 1 := div_le_self zero_le_one (by simp)
  have hl : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z,hz,σ,hσ,h⟩ := regular_subseq (hg := hg) hy hm hl hw
    (B := fun _ => hw.toLp _) (fun _ => hw.coeFn_toLp) (weak_of_strong tendsto_const_nhds)
  exact ⟨z,hz,y,σ,hy,hσ,h⟩

theorem regular_tendsto (hy : LinearHeat T x w y) (hg : Allowed g) :
    ∃ (n : ℕ → ℕ) (v : ℕ → Path g), StrictMono n ∧
      (∀ k, RegularPath (pure_model hg) (Interpolation.mesh_pos (n k)) T x w (v k)) ∧
      TendstoUniformlyOn v y atTop (Icc 0 T) := by
  obtain ⟨z,hz,v,n,hv,hn,hl⟩ := mesh hg hy.nonneg x hy.forcing
  refine ⟨n,v ∘ n,hn,fun _ => hv _,Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε he] with k hk t ht
  rw [dist_le_zero.mp (by simpa using hy.nonexpansive hz hg ht : dist (y t) (z t) ≤ 0)]
  exact hk t ht

theorem smooth (hy : LinearHeat T x w y) (hg : Allowed g) (hx : ‖x‖ ≤ R)
    (hw : (∫ r, ‖w r‖^2 ∂dt 0 T) ≤ 2*M) (hs : 0 < s) (ht : s ≤ T) :
    y s ∈ closure (gradientBall g (Real.sqrt (2*energyCap g R M s))) := by
  obtain ⟨n,v,hn,hv,hl⟩ := hy.regular_tendsto hg
  have h1 (k : ℕ) : Interpolation.mesh (n k) ≤ 1 := div_le_self zero_le_one (by simp)
  have hm : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hE (k : ℕ) := ((hv k).energy_le (h1 k) hw hs ht).trans (smooth_le hx hs)
  have hq := resolve_close (pure_model hg) (fun k => Interpolation.mesh_pos (n k))
    (hm.comp hn.tendsto_atTop) hE
  have h := (hl.tendsto_at (show s ∈ Icc 0 T from ⟨hs.le,ht⟩)).sub hq
  simp only [sub_zero,sub_sub_cancel] at h
  exact mem_closure_of_tendsto h (Eventually.of_forall fun i =>
    resolve_in_gradientBall (pure_model hg) _ (hE i))

end LinearHeat
end HeatSelection
