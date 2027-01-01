module

public import HeatProof.DensityTangent

/-!
# Vanishing first-order error at both wells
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


theorem shrink_dist (x y : ℝ) :
    |shrink x-shrink y| ≤ (|x|+|y|)*|x-y| := by
  have h := congrArg (1-·) (secant_slope x)
  have h' := congrArg (1-·) (secant_slope y)
  rw [show shrink x-shrink y =
    secant y*(slope y-slope x)+(secant y-secant x)*slope x by linarith only [h,h']]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_sub_comm x y,add_mul,add_comm (|x| * _),mul_comm |x|]
  exact add_le_add (mul_le_mul (secant_le y) (slope_dist _ _) (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul (secant_dist _ _) (slope_le x) (abs_nonneg _) (abs_nonneg _))

theorem linear_le (n v x s : ℝ) (hn : 0 ≤ n) :
    |linear n v x s| ≤ 2*|s| * ((n*(|x|+|s|)+2*|v|)*|s-x|) := by
  rw [linear,abs_mul,abs_mul,abs_of_pos two_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hn,add_mul,mul_assoc,mul_comm 2 |v|,mul_assoc]
  apply add_le_add
  · rw [abs_sub_comm s x]; exact mul_le_mul_of_nonneg_left (shrink_dist x s) hn
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [add_sub_add_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (slope_dist _ _) (secant_dist _ _))

theorem linear_error {α : ℝ} (hn : 0 ≤ n)
    (ha : n*(|d*a|+|z*a|)+2*|v| ≤ α) (y : ℝ) :
    -(α*((z*(z-d))^2*a^4+(y-z*a)^2)) ≤ linear n v (d*a) (z*a)*(y-z*a) := by
  apply le_trans _ (neg_abs_le _)
  apply neg_le_neg
  have hp : 0 ≤ α := by exact le_trans (by positivity) ha
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (linear_le n v _ _ hn) (abs_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (by positivity)) (abs_nonneg _)).trans
  have ht := sq_nonneg (|z*a| * |z*a-d*a|-|y-z*a|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs,sq_abs] at ht
  linarith only [mul_nonneg hp ht]

end Loss
end HeatSelection.Switch
