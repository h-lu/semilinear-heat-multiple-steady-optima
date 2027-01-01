module

public import HeatProof.MatchedOrder

/-!
# Strict positivity at the limiting equal-cost arc
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem Matched.jac_center (he : Matched R θ u v) :
    jacSlope u v R = 3*v R/(2*v 0) := by
  rw [jacSlope,← he.center]
  ring

theorem Matched.jac_second (he : Matched R θ u v) :
    jacTwoSlope u v R = 3*(v R+R^2*u R^2*v R)/(4*v 0^2) := by
  rw [jacTwoSlope,jac]
  conv_rhs => lhs; rhs; lhs; rw [he.center]
  ring

theorem Matched.gap (he : Matched R θ u v) (hR : 0 < R) :
    6*θ*v 0*jacSlope u v R-3*θ*v 0^2*jacTwoSlope u v R < 4*jacSlope u v R^3 := by
  have hd := he.slope_pos hR.le he.initial
  have ha := he.center_pos hR he.initial
  have hb := he.initial
  have hθ := (eq_div_iff (show v 0^3 ≠ 0 by positivity)).mpr he.tie
  rw [he.jac_center,he.jac_second,hθ]
  field_simp
  linarith only [show 0 < R^2*u R^2 by positivity]

theorem Matched.strict (he : Matched R θ u v) (hR : 0 < R)
    (ha : 0 ≤ a) (ha' : 4*(a*jacSlope u v R^2) ≤ 1)
    (hb : b*jacSlope u v R+a*jacTwoSlope u v R ≤ 0) :
    θ*(3*v 0^2*b+6*v 0*a) < 1 := by
  have h := he.initial
  have hd := he.slope_pos hR.le h
  have hj : 0 < jacSlope u v R := by rw [he.jac_center];positivity
  have hθ : 0 < θ := pos_of_mul_pos_left
    (he.tie.symm ▸ (by positivity : 0 < 2*v R^2)) (by positivity : 0 ≤ v 0^3)
  apply lt_of_mul_lt_mul_right _ hj.le
  have hk := mul_le_mul_of_nonneg_left hb (show 0 ≤ 3*θ*v 0^2 by positivity)
  rcases ha.eq_or_lt with heq|h₁
  · rw [← heq] at hk ⊢
    linarith only [hk,hj]
  linarith only [hk,mul_lt_mul_of_pos_right (he.gap hR) h₁,mul_le_mul_of_nonneg_right ha' hj.le]

end HeatSelection.Cubic
