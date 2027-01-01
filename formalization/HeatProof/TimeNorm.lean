module

public import HeatProof.CompactPaths

/-!
# Time L² norms and a uniform square-root modulus
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Integration

variable {α E : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E}

theorem norm_sq_toLp (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [norm_sq_L2]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx using by rw [hx]

theorem integral_sq_le [IsFiniteMeasure μ] (hf : MemLp f 2 μ) :
    ‖∫ t, f t ∂μ‖ ^ 2 ≤ μ.real univ * ∫ t, ‖f t‖ ^ 2 ∂μ := by
  let a := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _
  let b := hf.norm.toLp _
  have he : (∫ t, ‖f t‖ ∂μ) = ⟪a,b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp,
      hf.norm.coeFn_toLp] with x hx hy
    simp only [a,b,hx,hy,Real.inner_apply,one_mul]
  have ha : ‖a‖^2 = μ.real univ := by
    rw [norm_sq_toLp]
    simp
  have hb : ‖b‖^2 = ∫ t, ‖f t‖^2 ∂μ := by
    rw [norm_sq_toLp]
    simp
  have h := norm_integral_le_integral_norm (μ := μ) f
  rw [he] at h
  rw [← ha,← hb,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))) _

end Integration

variable {s t a b : ℝ} {y v : Path g} {C : ℝ}

theorem Primitive.modulus_le (hy : Primitive a b y v) (hv : MemLp v 2 (dt a b))
    (hc : (∫ r, ‖v r‖ ^ 2 ∂dt a b) ≤ C)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    dist (y s) (y t) ^ 2 ≤ dist s t * C := by
  have hm := dt_mono hs.1 ht.2
  rw [dist_comm,dist_eq_norm,hy.sub_eq_integral ht hs,← dt_integral hst,
    dist_comm s,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),← dt_univ hst]
  exact (integral_sq_le (hv.mono_measure hm)).trans (mul_le_mul_of_nonneg_left
    ((integral_mono_measure hm (Eventually.of_forall fun _ => sq_nonneg _)
      (norm_sq_integrable hv)).trans hc) measureReal_nonneg)

theorem Primitive.modulus (hy : Primitive a b y v) (hv : MemLp v 2 (dt a b))
    (hc : (∫ r, ‖v r‖ ^ 2 ∂dt a b) ≤ C)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (y s) (y t) ^ 2 ≤ dist s t * C := by
  rcases le_total s t with h|h
  · exact hy.modulus_le hv hc hs ht h
  · rw [dist_comm,dist_comm s]
    exact hy.modulus_le hv hc ht hs h

end HeatSelection
