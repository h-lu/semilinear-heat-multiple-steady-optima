module

public import HeatProof.SourceCompact

/-!
# Vanishing force errors and the reversed equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {T t R M : ℝ} {x : H g} {w y : Path g}
    {X : ℕ → H g} {W Y Z : ℕ → Path g} {d : ℕ → ℝ}

theorem uniform_reverse (hl : TendstoUniformlyOn Y y atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun n => backwards T (Y n)) (backwards T y) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε] with n hn r hr
  exact hn (T-r) ⟨sub_nonneg.mpr hr.2,sub_le_self T hr.1⟩

theorem reverse_sq (T : ℝ) (f : Path g) :
    (∫ r, ‖backwards T f r‖^2 ∂dt 0 T) = ∫ r, ‖f r‖^2 ∂dt 0 T :=
  (backwards_whole T).integral_comp (MeasurableEquiv.subLeft T).measurableEmbedding
    (fun r => ‖f r‖^2)

theorem LinearHeat.closed_error (hg : Allowed g) (ht : 0 ≤ T)
    (hy : ∀ n, LinearHeat T (Y n 0) (W n) (Y n))
    (hl : TendstoUniformlyOn Y y atTop (Icc 0 T))
    (hz : ∀ n, ContinuousOn (Z n) (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (hu : TendstoUniformlyOn Z w atTop (Icc 0 T))
    (he : ∀ n, (∫ r, ‖W n r - Z n r‖^2 ∂dt 0 T) ≤ d n)
    (hd : Tendsto d atTop (𝓝 0)) : LinearHeat T (y 0) w y := by
  have hm n := dt_memLp (hz n) 2
  refine LinearHeat.closed hg ht hy (dt_memLp hw 2) ?_ hl
  apply (uniform_time_limit hm (dt_memLp hw 2) hu).congr_dist
  have h (n) : dist ((hm n).toLp _) ((hy n).forcing.toLp _) ≤ Real.sqrt (d n) := by
    rw [dist_comm,dist_eq_norm,← MemLp.toLp_sub]
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_toLp]
    exact he n
  exact squeeze_zero (fun _ => dist_nonneg) h (by simpa using hd.sqrt)

theorem force_sq_of_error {z : Path g} {δ : ℝ} (ht : 0 ≤ T)
    (hw : MemLp w 2 (dt 0 T)) (hz : ContinuousOn z (Icc 0 T))
    (hb : ∀ r ∈ Icc 0 T, ‖z r‖ ≤ R) (he : (∫ r, ‖w r - z r‖^2 ∂dt 0 T) ≤ δ)
    (hd : δ ≤ 1) : (∫ r, ‖w r‖^2 ∂dt 0 T) ≤ 2*(1+T*R^2) := by
  have hm := dt_memLp hz 2
  have h := integral_mono_ae (norm_sq_integrable hw)
    (((norm_sq_integrable (hw.sub hm)).add (norm_sq_integrable hm)).const_mul 2)
    (Eventually.of_forall (fun r => show ‖w r‖^2 ≤ 2*(‖(w-z) r‖^2+‖z r‖^2) by
      simpa only [Pi.sub_apply,sub_add_cancel] using add_norm_sq (w r-z r) (z r)))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (norm_sq_integrable (hw.sub hm))
    (norm_sq_integrable hm)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (he.trans hd)
    (uniform_sq_bound hm ht ((dt_ae _ _).mono fun r hr => hb r (Ioo_subset_Icc_self hr))))
    zero_le_two)

end HeatSelection
