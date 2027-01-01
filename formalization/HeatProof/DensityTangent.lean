module

public import HeatProof.CostDensity

/-!
# Global lower support for the exact nonlinear density
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Loss
variable {n v x y s a z d : ℝ}


theorem shrink_ge (x : ℝ) : 1-|x| ≤ shrink x := by
  have hh := (le_abs_self _).trans ((abs_mul _ _).le.trans
    ((mul_le_of_le_one_right (abs_nonneg _) (slope_bound x)).trans (secant_le x)))
  linarith only [hh,secant_slope x]

theorem slope_support (s y : ℝ) :
    2*(shape y-shape s-slope s*(y-s)) ≤ (y-s)^2 := by
  by_cases h : 0 ≤ shape y-shape s-slope s*(y-s)
  · linarith only [shape_rest s y,mul_le_mul_of_nonneg_right (root_ge s) h,
      sq_nonneg (shape y-shape s)]
  linarith only [not_le.mp h,sq_nonneg (y-s)]

theorem cubic_support (s y : ℝ) :
    |y*shape y-s*shape s-s*(slope s+secant s)*(y-s)| ≤ 2*(y-s)^2 := by
  have h : |s*(shape y-shape s-slope s*(y-s))| ≤ (y-s)^2 := by
    have hn : |s| ≤ root s := by nlinarith only [root_sq s,sq_abs s,root_ge s]
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right hn (abs_nonneg _)).trans
    rw [← abs_of_pos (root_pos s),← abs_mul,abs_le]
    have hs : (shape y-shape s)^2 ≤ (y-s)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (shape_dist y s) 2
    constructor <;> linarith only [shape_rest s y,hs,sq_nonneg (shape y-shape s)]
  rw [show y*shape y-s*shape s-s*(slope s+secant s)*(y-s) =
    (y-s)*(shape y-shape s)+s*(shape y-shape s-slope s*(y-s)) by
      linarith only [congrArg (· * (y-s)) (secant_shape s)]]
  apply (abs_add_le _ _).trans
  rw [two_mul,abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (shape_dist y s) (abs_nonneg _)).trans_eq
    (by rw [← sq,sq_abs])) h

theorem tangent (n v x s y : ℝ) (hn : 0 ≤ n) :
    value n v x s + linear n v x s*(y-s) - (n*|x|+6*|v|)*(y-s)^2 ≤ value n v x y := by
  let C := y*shape y-s*shape s-s*(slope s+secant s)*(y-s)
  have he : -(6*|v| *(y-s)^2) ≤ v*(2*C-(slope x+secant x)*(y-s)^2) := by
    apply le_trans _ (neg_abs_le _)
    apply neg_le_neg
    rw [abs_mul,mul_assoc,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos two_pos,abs_of_nonneg (sq_nonneg (y-s))]
    have hi := mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (slope_bound x) (secant_bound x))) (sq_nonneg (y-s))
    unfold C
    linarith only [hi,cubic_support s y]
  unfold value linear
  unfold C at he
  linarith only [he,mul_le_mul_of_nonneg_left (slope_support s y) hn,
    mul_le_mul_of_nonneg_left (shrink_ge x) (mul_nonneg hn (sq_nonneg (y-s))),
    congrArg (n*(y-s) * ·) (shrink_slope s)]

end Loss
end HeatSelection.Switch
