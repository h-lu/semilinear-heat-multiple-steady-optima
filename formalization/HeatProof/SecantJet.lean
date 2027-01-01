module

public import HeatProof.SecantBounds

/-!
# Algebraic first jet of the scalar secant
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def increment (x : ℝ) := 1/(root x * (root x + 1))

theorem inc_mul (x : ℝ) : increment x * (root x + 1) = shrink x := by
  rw [increment,shrink,← div_div,div_mul_cancel₀ _ (add_pos (root_pos _) one_pos).ne']

theorem inc_times (x : ℝ) : increment x*x = slope x-secant x := by
  unfold increment slope secant
  have hp := root_pos x
  field_simp
  ring

theorem secant_slope (x : ℝ) : secant x * slope x = 1-shrink x := by
  rw [slope,← mul_div_assoc,secant_shape,shape,shrink,sub_div,div_self (root_pos x).ne']

theorem inc_error (x y : ℝ) :
    |secant y-secant x-increment x*(y-x)| ≤ (y-x)^2 := by
  have he : (secant y-secant x-increment x*(y-x))*(root x+1) =
      -(secant x*(shape y-shape x-slope x*(y-x))) -
        (secant y-secant x)*(shape y-shape x) := by
    rw [sub_mul,mul_right_comm (increment x),inc_mul,
      mul_sub (secant x),← mul_assoc (secant x) (slope x),secant_slope]
    have hh := secant_decomp x y
    simp only [shape] at hh ⊢
    linarith only [hh]
  have hh := abs_sub (-(secant x*(shape y-shape x-slope x*(y-x))))
    ((secant y-secant x)*(shape y-shape x))
  rw [← he,abs_mul,abs_of_pos (add_pos (root_pos x) one_pos),abs_neg,abs_mul,abs_mul] at hh
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) (secant_bound x)).trans (shape_rest_le x y)
  have h₂ := mul_le_mul (secant_dist y x) (shape_dist y x) (abs_nonneg _) (abs_nonneg _)
  rw [← sq,sq_abs] at h₂
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left (root_ge x)
    (abs_nonneg (secant y-secant x-increment x*(y-x)))]

theorem secant_center (x : ℝ) :
    shrink x - 1 + secant x^2 = -secant x*(increment x*x) := by
  rw [inc_times,neg_mul,mul_sub,secant_slope]
  ring

end HeatSelection.Switch
