module

public import HeatProof.UniformBounds

/-!
# Smoothing estimates for the true trajectories after a positive time
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

theorem Heat.regular_tendsto (hy : Heat P T x u y) (hp : Model P) :
    ∃ (n : ℕ → ℕ) (v : ℕ → Path g), StrictMono n ∧
      (∀ k, RegularPath hp (Interpolation.mesh_pos (n k)) T x (force hp.geometry u) (v k)) ∧
      TendstoUniformlyOn v y atTop (Icc 0 T) := by
  obtain ⟨z,hz,v,n,hv,hn,hl⟩ := regular_mesh hp hy.1 x hy.2.1
  refine ⟨n,v ∘ n,hn,fun _ => hv _,Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε he] with k hk t ht
  rw [hy.unique hz hp EventuallyEq.rfl ht]
  exact hk t ht

theorem Heat.work_le (hy : Heat P T x u y) (hp : Model P) (hc : cost P T u y ≤ M) :
    (∫ r, ‖force hp.geometry u r‖^2 ∂dt 0 T) ≤ 2*M := by
  simpa only [force,LinearIsometry.norm_map] using
    (hy.effort_le hp).trans (mul_le_mul_of_nonneg_left hc zero_le_two)

def energyCap (g : Geometry) (R M s : ℝ) := (R^2 + 2*M / strength g) / s + M

theorem smooth_le (hx : ‖x‖ ≤ R) (hs : 0 < s) :
    smoothBound g x (2*M) s ≤ energyCap g R M s := by
  unfold smoothBound energyCap
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact add_le_add_left (div_le_div_of_nonneg_right
    (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) _) hs.le) _

theorem Heat.smooth (hy : Heat P T x u y) (hp : Model P) (hx : ‖x‖ ≤ R)
    (hc : cost P T u y ≤ M) (hs : 0 < s) (ht : s ≤ T) :
    y s ∈ closure (gradientBall g (Real.sqrt (2*energyCap g R M s))) := by
  obtain ⟨n,v,hn,hv,hl⟩ := hy.regular_tendsto hp
  have h1 (k : ℕ) : Interpolation.mesh (n k) ≤ 1 := div_le_self zero_le_one (by simp)
  have hm : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hE (k : ℕ) := ((hv k).energy_le (h1 k) (hy.work_le hp hc) hs ht).trans (smooth_le hx hs)
  have hq := resolve_close hp (fun k => Interpolation.mesh_pos (n k))
    (hm.comp hn.tendsto_atTop) hE
  have h := (hl.tendsto_at (show s ∈ Icc 0 T from ⟨hs.le,ht⟩)).sub hq
  simp only [sub_zero,sub_sub_cancel] at h
  exact mem_closure_of_tendsto h (Eventually.of_forall fun i =>
    resolve_in_gradientBall hp _ (hE i))

theorem Heat.modulus (hy : Heat P T x u y) (hp : Model P) (hx : ‖x‖ ≤ R)
    (hc : cost P T u y ≤ M) (hs : 0 < s) (ha : a ∈ Icc s T) (hb : b ∈ Icc s T) :
    dist (y a) (y b)^2 ≤ dist a b * (2*energyCap g R M s + 2*M) := by
  obtain ⟨n,v,hn,hv,hl⟩ := hy.regular_tendsto hp
  have h1 (k : ℕ) : Interpolation.mesh (n k) ≤ 1 := div_le_self zero_le_one (by simp)
  have ht := ha.1.trans ha.2
  have hL := Icc_subset_Icc hs.le (le_refl T)
  apply le_of_tendsto (((hl.tendsto_at (hL ha)).dist (hl.tendsto_at (hL hb))).pow 2)
  refine Eventually.of_forall fun k => ?_
  have ho := dt_mono hs.le (le_refl T)
  exact ((hv k).primitive.restrict hs.le le_rfl).modulus ((hv k).rate.mono_measure ho)
    (((hv k).rate_le (h1 k) (hy.work_le hp hc) hs ht).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (smooth_le hx hs) zero_le_two) _)) ha hb

theorem Model.cut_compact (hp : Model P) (R E : ℝ) (hs : 0 < s) :
    ∃ K : Set (H g), IsCompact K ∧
      ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, ‖x‖ ≤ R → Heat P T x u y →
        cost P T u y - value P T x ≤ E → ∀ t ∈ Icc s T, y t ∈ K := by
  obtain ⟨S,_,_,hS⟩ := hp.bounded_states R E
  obtain ⟨C,_,hC⟩ := hp.window_bound R E s
  refine ⟨_,gradientBall_compact hp.geometry (Real.sqrt (2*energyCap g S C s)),?_⟩
  intro T x u y hx hy he t ht
  have ha := sub_nonneg.mpr ht.1
  have hb := sub_le_self t hs.le
  have hc := hC hx hy he ha hb ht.2 (by linarith)
  rw [← part_cost] at hc
  have hz := hy.part hp.geometry ha hb ht.2
  have h := hz.smooth hp (hS hx hy he _ ⟨ha,hb.trans ht.2⟩) hc hs (by linarith)
  simpa only [offset,sub_add_cancel] using h

end HeatSelection
