module

public import HeatProof.SpaceTime

/-!
# Powers of the joint space-time weight and a lower bound on successive moments
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman
variable {α τ s T c M L : ℝ} {y v h : Path g} {hg : Allowed g}
variable {χ : ℝ → ℝ} {n : ℕ}

def power (α : ℝ) (χ : ℝ → ℝ) (y : Path g) (n : ℕ) (t : ℝ) :=
  (χ t)^n • W g α n (y t)
def massN (α : ℝ) (χ : ℝ → ℝ) (y : Path g) (s T : ℝ) (n : ℕ) :=
  ∫ t, ‖power α χ y n t‖^2 ∂dt s T

theorem power_cont (α : ℝ) (hχ : Continuous χ) (hy : ContinuousOn y (Icc s T)) (n : ℕ) :
    ContinuousOn (power α χ y n) (Icc s T) :=
  (hχ.pow n).continuousOn.smul ((W g α n).continuous.comp_continuousOn hy)

theorem power_int (α : ℝ) (hχ : Continuous χ) (hy : ContinuousOn y (Icc s T)) (n : ℕ) :
    Integrable (fun t => ‖power α χ y n t‖^2) (dt s T) :=
  dt_cont_int ((power_cont α hχ hy n).norm.pow 2)

theorem massN_nonneg (α : ℝ) (χ : ℝ → ℝ) (y : Path g) (s T : ℝ) (n : ℕ) :
    0 ≤ massN α χ y s T n := integral_nonneg fun _ => sq_nonneg _

theorem power_ae (α : ℝ) (χ : ℝ → ℝ) (y : Path g) (n : ℕ) (t : ℝ) :
    ∀ᵐ ξ ∂dx g, power α χ y n t ξ = (χ t * weight α 1 ξ)^n * y t ξ := by
  filter_upwards [W_ae g α n (y t),Lp.coeFn_smul (χ t ^ n) (W g α n (y t))] with ξ h₁ h₂
  simp only [power,h₂,h₁,Pi.smul_apply,smul_eq_mul,weight,Function.comp_apply,
    one_mul,Real.exp_nat_mul,mul_pow,mul_assoc]

theorem W_succ (α : ℝ) (n : ℕ) (z : H g) :
    W g α (↑(n+1:ℕ)) z = W g α 1 (W g α n z) := by
  apply Lp.ext
  filter_upwards [W_ae g α (↑(n+1:ℕ)) z,W_ae g α 1 (W g α n z),W_ae g α n z]
    with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [weight,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul,Real.exp_add]
  ring

theorem power_ineq (α : ℝ) (χ : ℝ → ℝ) (y : Path g) (t : ℝ) (n : ℕ) (hc : 0 ≤ c) :
    c^n * (‖power α χ y 1 t‖^2 - c*‖power α χ y 0 t‖^2) ≤
      ‖power α χ y (n+1) t‖^2 - c*‖power α χ y n t‖^2 := by
  let Y := fun n => power α χ y n t
  have hi (n : ℕ) := norm_sq_integrable (Lp.memLp (Y n))
  simp only [norm_sq_L2]
  simp only [← integral_const_mul]
  rw [← integral_sub (hi 1) ((hi 0).const_mul c),← integral_const_mul,
    ← integral_sub (hi (n+1)) ((hi n).const_mul c)]
  refine integral_mono_ae (((hi 1).sub ((hi 0).const_mul c)).const_mul _)
    ((hi (n+1)).sub ((hi n).const_mul c)) ?_
  filter_upwards [power_ae α χ y (n+1) t,power_ae α χ y n t,
    power_ae α χ y 1 t,power_ae α χ y 0 t] with ξ h₁ h₂ h₃ h₄
  simp only [Y,Real.norm_eq_abs,sq_abs,h₁,h₂,h₃,h₄,mul_pow,pow_one,pow_zero,one_mul]
  have hp (a b : ℝ) : c^n*(a^2*b^2-c*b^2) ≤ (a^(n+1))^2*b^2 - c*((a^n)^2*b^2) := by
    rw [pow_succ a n,mul_pow,← pow_mul a n 2,Nat.mul_comm n 2,pow_mul]
    have he : 0 ≤ ((a^2)^n-c^n)*(a^2-c) := by
      rcases le_total c (a^2) with h|h
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hc h _)) (sub_nonneg.mpr h)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) h _))
        (sub_nonpos.mpr h)
    linarith only [mul_nonneg he (sq_nonneg b)]
  simpa only [mul_pow] using hp (χ t * weight α 1 ξ) (y t ξ)

end Carleman
end HeatSelection
