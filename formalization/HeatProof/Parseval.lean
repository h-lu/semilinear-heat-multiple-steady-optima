module

public import HeatProof.Moment

/-!
# Fourier energy of fields on a bounded time interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


open scoped FourierTransform
open Real

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {s T : ℝ} {u : ℝ → Lp ℝ 2 μ}

theorem iField_eq (x : Lp ℝ 2 μ) : iField x = Complex.I • ofField x := by
  apply Lp.ext
  filter_upwards [iField_ae x,ofField_ae x,Lp.coeFn_smul Complex.I (ofField x)] with ξ hi ho hs
  simp only [hi,hs,Pi.smul_apply,smul_eq_mul,ho]

theorem complex_action (η t : ℝ) (x : Lp ℝ 2 μ) :
    Complex.exp ((↑(-2 * π * t * η) : ℂ) * Complex.I) • ofField x =
      cw (2 * π * η) t • ofField x + sw (2 * π * η) t • iField x := by
  rw [show -2 * π * t * η = -(2 * π * η * t) by ring]
  conv_lhs => lhs;rw [← Complex.re_add_im (Complex.exp _)]
  simp only [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,
    Real.sin_neg,add_smul,mul_smul,Complex.coe_smul,iField_eq,cw,sw]
  rfl

theorem fourier_moment (hu : MemLp u 2 (dt s T)) (η : ℝ) :
    𝓕 ((Icc s T).indicator (ofField ∘ u)) η =
    combine (moment s T (cw (2*π*η)) u) (moment s T (sw (2*π*η)) u) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he : (fun t : ℝ => Complex.exp ((↑(-2 * π * t * η) : ℂ) * Complex.I) •
      (Icc s T).indicator (ofField ∘ u) t) = (Icc s T).indicator (fun t =>
        cw (2*π*η) t • ofField (u t) + sw (2*π*η) t • iField (u t)) := by
    ext1 t
    by_cases hi : t ∈ Icc s T
    · simp only [indicator_of_mem hi,Function.comp_apply,complex_action]
    simp [hi]
  rw [he,integral_indicator measurableSet_Icc,combine,
    ← moment_clm (cw_cont _) hu ofField,← moment_clm (sw_cont _) hu iField]
  exact integral_add (moment_int (cw_cont _) (ofField.comp_memLp' hu))
    (moment_int (sw_cont _) (iField.comp_memLp' hu))

def band {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s T : ℝ) (u : ℝ → E)
    (η : ℝ) := ‖moment s T (cw (2*π*η)) u‖^2 + ‖moment s T (sw (2*π*η)) u‖^2

theorem parseval (hu : MemLp u 2 (dt s T)) :
    Integrable (band s T u) ∧ (∫ η, band s T u η) = ∫ t, ‖u t‖^2 ∂dt s T := by
  have hm : MemLp (ofField ∘ u) 2 (dt s T) := ofField.comp_memLp' hu
  have hf := fourier_energy ((integrable_indicator_iff measurableSet_Icc).mpr
    (hm.integrable (by norm_num))) ((memLp_indicator_iff_restrict
      measurableSet_Icc.nullMeasurableSet).mpr hm)
  have he : (fun t => ‖(Icc s T).indicator (ofField ∘ u) t‖^2) =
      (Icc s T).indicator (fun t => ‖u t‖^2) := by
    ext1 t
    by_cases ht : t ∈ Icc s T <;> simp [ht]
  simp only [fourier_moment hu,combine_norm,he,integral_indicator measurableSet_Icc] at hf
  exact hf

end HeatSelection
