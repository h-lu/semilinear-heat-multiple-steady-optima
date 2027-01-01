module

public import HeatProof.Layers

/-!
# A smooth weight which vanishes at both endpoints
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s T t u μ K R : ℝ}

def pin (μ s T t : ℝ) :=
  (shell μ s T t)⁻¹ - (shell μ s T s)⁻¹^2 * shell μ s T t

def pinSlope (μ s T t : ℝ) :=
  -slopeShell μ s T t * ((shell μ s T t)⁻¹^2 + (shell μ s T s)⁻¹^2)

theorem pin_start (μ s T : ℝ) : pin μ s T s = 0 := by
  have h := shell_pos μ s T s
  unfold pin
  field_simp
  ring

theorem pin_end (μ s T : ℝ) : pin μ s T T = 0 := by
  have he : shell μ s T T = shell μ s T s := by simp [shell,add_comm]
  rw [pin,he]
  exact pin_start μ s T

theorem pinSlope_cont (μ s T : ℝ) : Continuous (pinSlope μ s T) :=
  (slopeShell_cont μ s T).neg.mul ((((shell_cont μ s T).inv₀
    (fun t => (shell_pos μ s T t).ne')).pow 2).add continuous_const)

theorem pin_deriv (μ s T t : ℝ) : HasDerivAt (pin μ s T) (pinSlope μ s T t) t := by
  have h := shell_deriv μ s T t
  convert (h.inv (shell_pos μ s T t).ne').sub
    (h.const_mul ((shell μ s T s)⁻¹^2)) using 1
  · rfl
  unfold pinSlope
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem pin_cont (μ s T : ℝ) : Continuous (pin μ s T) :=
  continuous_iff_continuousAt.mpr fun t => (pin_deriv μ s T t).continuousAt

theorem pin_tail (μ s T t : ℝ) :
    (shell μ s T s)⁻¹^2 * shell μ s T t ≤ shell μ s T t := by
  have hs : 1 ≤ shell μ s T s := by
    simp only [shell,sub_self,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  exact mul_le_of_le_one_left (shell_pos _ _ _ _).le
    (pow_le_one₀ (inv_nonneg.mpr (shell_pos _ _ _ _).le) (inv_le_one_of_one_le₀ hs))

theorem pin_inv (μ s T t : ℝ) :
    (shell μ s T t)⁻¹^2 ≤ 2*(pin μ s T t)^2 + 2*(shell μ s T t)^2 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (shell_pos _ _ _ _).le)
    (pin_tail μ s T t) 2
  have he := sq_nonneg (pin μ s T t - (shell μ s T s)⁻¹^2 * shell μ s T t)
  unfold pin at *
  linarith only [he,hh]

theorem pin_slope_bound (hμ : 0 ≤ μ) (s T t : ℝ) :
    pinSlope μ s T t ^ 2 ≤ μ^2 * (2 * pin μ s T t ^ 2 + 8 * shell μ s T t ^ 2) := by
  have ht := shell_pos μ s T t
  have he : |pinSlope μ s T t| ≤ μ * (|pin μ s T t| + 2*shell μ s T t) := by
    rw [pinSlope,abs_mul,abs_neg,abs_of_nonneg (add_nonneg
      (sq_nonneg (shell μ s T t)⁻¹) (sq_nonneg (shell μ s T s)⁻¹))]
    refine (mul_le_mul_of_nonneg_right (slopeShell_le hμ _ _ _) (by positivity)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hμ
    have h : shell μ s T t * (shell μ s T t)⁻¹^2 = (shell μ s T t)⁻¹ := by field_simp
    have ha := le_abs_self (pin μ s T t)
    unfold pin at ha ⊢
    linarith only [h,ha,pin_tail μ s T t]
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have ha := sq_nonneg (|pin μ s T t| - 2 * shell μ s T t)
  linarith only [ha,sq_abs (pin μ s T t)]

end HeatSelection
