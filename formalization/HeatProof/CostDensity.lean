module

public import HeatProof.SecantJet

/-!
# Scalar density left by the quadratic completion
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


def value (n v x y : ℝ) := n*(shrink x*y^2-2*shape y) +
  v*(2*y*shape y-(slope x+secant x)*y^2)

def tilt (n v x : ℝ) := n*secant x+v

def linear (n v x s : ℝ) :=
  2*s*(n*(shrink x-shrink s)+v*(slope s+secant s-(slope x+secant x)))

theorem value_eq (n v x y : ℝ) :
    value n v x y = y^2*(n*(secant y-secant x)^2 +
      tilt n v x*(2*(secant y-secant x)-increment x*x)) := by
  have he : y^2-2*shape y = secant y^2*y^2 := by
    rw [← mul_pow,secant_shape];linarith only [shape_sq y]
  have hs := secant_center x
  rw [inc_times] at hs
  unfold value tilt
  rw [inc_times]
  linarith only [congrArg (n * ·) he,congrArg (n*y^2 * ·) hs,
    congrArg (v*y * ·) (secant_shape y)]

theorem center (n v x : ℝ) : value n v x x = -(x^3*(tilt n v x * increment x)) := by
  rw [value_eq]
  ring

theorem axial (n v a z d : ℝ) (hd : 0 < d) :
    value n v (d*a) (z*a) =
      ((z/d)^2*(3-2*(z/d)))*value n v (d*a) (d*a) +
      (z*a)^2*(n*(secant (z*a)-secant (d*a))^2 +
        2*tilt n v (d*a)*(secant (z*a)-secant (d*a)-increment (d*a)*(z*a-d*a))) := by
  rw [center,value_eq]
  field_simp
  ring

theorem far (n v x y : ℝ) (hn : 0 ≤ n) :
    n*(shape y)^2 - (n*|x|+4*|v|)*y^2 ≤ value n v x y := by
  have hs : 1 - shrink x ≤ |x| := by
    rw [← secant_slope]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      ((mul_le_of_le_one_right (abs_nonneg _) (slope_bound _)).trans (secant_le _)))
  have hv : -(4*|v|) ≤ v*(2*secant y-(slope x+secant x)) := by
    apply le_trans _ (neg_abs_le _)
    apply neg_le_neg
    rw [abs_mul,mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos two_pos]
    linarith only [abs_add_le (slope x) (secant x),secant_bound y,secant_bound x,slope_bound x]
  unfold value
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg y),
    mul_le_mul_of_nonneg_right hs (mul_nonneg hn (sq_nonneg y)),
    congrArg (n * ·) (shape_sq y),congrArg (v*y * ·) (secant_shape y)]

end Loss
end HeatSelection.Switch
