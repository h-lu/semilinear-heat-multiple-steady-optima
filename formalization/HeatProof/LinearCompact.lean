module

public import HeatProof.LinearLimit

/-!
# Stability of the Dirichlet graph under weakly convergent distributed sources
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

theorem approximate (hy : LinearHeat T x w y) (hg : Allowed g) (k : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (z : Path g), k ≤ n ∧
      RegularPath (pure_model hg) (Interpolation.mesh_pos n) T x w z ∧
      ∀ t ∈ Icc 0 T, dist (y t) (z t) < η := by
  obtain ⟨σ,v,hσ,hv,hl⟩ := hy.regular_tendsto hg
  obtain ⟨j,hj,h⟩ := ((hσ.tendsto_atTop.eventually (eventually_ge_atTop k)).and
    (Metric.tendstoUniformlyOn_iff.mp hl η hη)).exists
  exact ⟨σ j,v j,hj,hv _,h⟩

theorem weak_subseq_fixed (hg : Allowed g) (hy : ∀ k, LinearHeat T x (W k) (Y k))
    (hw : MemLp w 2 (dt 0 T)) (hb : ∀ k, ⇑(B k) =ᵐ[dt 0 T] W k)
    (hB : WeakLimit B (hw.toLp _)) :
    ∃ z, LinearHeat T x w z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 T) := by
  choose n v hn hv he using fun k => (hy k).approximate hg k (Interpolation.mesh_pos k)
  have h1 (k : ℕ) : Interpolation.mesh (n k) ≤ 1 := div_le_self zero_le_one (by simp)
  have hm : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hq := hm.comp (tendsto_atTop_mono hn tendsto_id)
  obtain ⟨z,hz,σ,hσ,hl⟩ := regular_subseq (hg := hg) hv h1 hq hw hb hB
  refine ⟨z,hz,σ,hσ,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (ε/2) (half_pos hε),
    (hm.comp hσ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))] with j hj hmj t ht
  exact lt_of_le_of_lt (dist_triangle_right _ _ (v (σ j) t)) (add_halves ε ▸
    add_lt_add (hj t ht) ((he _ t ht).trans hmj) : _ < ε)

theorem weak_subseq (hg : Allowed g) (hy : ∀ k, LinearHeat T (X k) (W k) (Y k))
    (hx : Tendsto X atTop (𝓝 x)) (hw : MemLp w 2 (dt 0 T))
    (hb : ∀ k, ⇑(B k) =ᵐ[dt 0 T] W k) (hB : WeakLimit B (hw.toLp _)) :
    ∃ z, LinearHeat T x w z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 T) := by
  choose v hv _ using fun k => mesh hg (hy k).nonneg x (hy k).forcing
  obtain ⟨z,hz,σ,hσ,hl⟩ := weak_subseq_fixed hg hv hw hb hB
  refine ⟨z,hz,σ,hσ,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (hx.comp hσ.tendsto_atTop) (ε/2) (half_pos hε)] with j hj hxj t ht
  apply lt_of_le_of_lt (dist_triangle_right _ _ (v (σ j) t))
  exact (add_lt_add (hj t ht) (((hy _).nonexpansive (hv _) hg ht).trans_lt hxj)).trans_eq
    (add_halves ε)

end LinearHeat

theorem BoundedBy.of_tendsto (hx : Tendsto X atTop (𝓝 x))
    (h : ∀ n, BoundedBy (X n) R) : BoundedBy x R := by
  obtain ⟨σ,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  filter_upwards [hs,ae_all_iff.mpr h] with ξ hξ hr
  exact le_of_tendsto hξ.abs (Eventually.of_forall fun k => hr (σ k))

end HeatSelection
