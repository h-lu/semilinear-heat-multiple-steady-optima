module

public import HeatProof.CollarBootstrap

/-!
# The collar estimates with the cubic small-control factor
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}

theorem Collar.congr (hu : Collar d u a b c) (h : ∀ i, b i = e i) :
    Collar d u a e c := by rwa [← funext h]

theorem steady_collar (hd : 0 < d) (hd' : d ≤ 1)
    (he : ∀ i, Arc d (u i) (v i)) (ha : Coeff a)
    (hm : 0 ≤ M) (hb : ∀ i, ∀ t ∈ Icc 0 d, |u i t| ≤ M*|a i|) :
    Collar d u (fun i => v i 0) (fun i => v i 0^3) (fun i => a i^3) := by
  let U (i : ι) (t : ℝ) := (a i)⁻¹ * u i t
  let V (i : ι) (t : ℝ) := (a i)⁻¹ * v i t
  have hu : Size d 0 U := by
    refine Size.of_bound hm ?_
    intro i t ht
    unfold U
    rw [abs_mul,abs_inv]
    by_cases h : a i = 0
    · simpa [h] using hm
    rw [inv_mul_le_iff₀ (abs_pos.mpr h),mul_comm]
    exact hb i t ht
  have h₀ (i) : U i 0 = 0 := by simp [U,(he i).wall]
  have h₂ (i) : Equation 0 d (U i) (V i) (fun t => (a*a) i * (U i t)^3) := by
    apply ((he i).scale (a i)⁻¹).congr
    apply Eventually.of_forall
    intro t
    simp only [U,Pi.mul_apply]
    by_cases hi : a i = 0
    · simp [hi]
    field_simp
  obtain ⟨b,hh⟩ := scaled_arc_second hd hd' (ha.mul ha) hu h₀ h₂
  have h₁ (i) : a i * V i 0 = v i 0 := by
    by_cases h : a i = 0
    · have hi := ((he i).abs_lower (right_mem_Icc.mpr hd.le)).trans (hb i d (right_mem_Icc.mpr hd.le))
      simp only [h,abs_zero,mul_zero] at hi
      rw [h,zero_mul]
      exact (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left hi hd)).symm
    simp [V,h]
  have he' (i) : Equation 0 d (u i) (v i) (weight (fun i => a i^3) (U*U*U) i) := by
    apply (he i).toEquation.congr
    filter_upwards [dt_ae_closed 0 d] with t ht
    have hx : a i * U i t = u i t := by
      by_cases h : a i = 0
      · have h₃ := hb i t ht
        rw [h,abs_zero,mul_zero,abs_nonpos_iff] at h₃
        rw [h,zero_mul,h₃]
      simp [U,h]
    simp only [weight,Pi.mul_apply]
    rw [← hx]
    ring
  refine ((((hh.mul hh hd').mul hh hd').collar hd.le (fun i => a i^3) he'
    (fun i => (he i).wall) (fun _ => rfl))).congr ?_
  intro i
  simp only [Pi.mul_apply]
  rw [← h₁ i]
  ring

end HeatSelection.Cubic
