module

public import HeatProof.ShiftedSteady

/-!
# Stationary identity fixing the amplitude and the sign of a tied well
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def core (y : H g) := multSlope y y - Shape y

theorem slope_id (x : ℝ) : x*slope x = shape x + shape x / root x := by
  unfold slope shape
  have hr := root_pos x
  field_simp
  nlinarith only [root_sq x]

theorem core_ae (y : H g) : ∀ᵐ ξ ∂dx g, core y ξ = shape (y ξ) / root (y ξ) := by
  filter_upwards [Lp.coeFn_sub (multSlope y y) (Shape y),multSlope_ae y y,Shape_ae y]
    with ξ h₁ h₂ h₃
  rw [core,h₁,Pi.sub_apply,h₂,h₃,mul_comm,slope_id,add_sub_cancel_left]

theorem core_norm (y : H g) : ‖core y‖ ≤ ‖Shape y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [core_ae y,Shape_ae y] with ξ h₁ h₂
  rw [h₁,h₂,norm_div,Real.norm_eq_abs (root _),abs_of_pos (root_pos _)]
  exact div_le_self (norm_nonneg _) (root_ge _)

theorem core_balance (D : Datum g) (y : H g) :
    D.readout y - ⟪y,D.mulN (Slope y)⟫_ℝ = ⟪core y,D.mulN (Shape y)⟫_ℝ := by
  rw [Datum.readout,L2.inner_def,L2.inner_def,L2.inner_def,← integral_const_mul,
    ← integral_sub ((L2.integrable_inner _ _).const_mul _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [bump_eq D.test,D.mulN_ae (Slope y),D.mulN_ae (Shape y),Slope_ae y,
    Shape_ae y,core_ae y] with ξ hn h₁ h₂ h₃ h₄ h₅
  simp only [Real.inner_apply,hn,h₁,h₂,h₃,h₄,h₅]
  have hi : 2*shape (y ξ) - y ξ*slope (y ξ) = shape (y ξ)/root (y ξ) * shape (y ξ) := by
    rw [slope_id]
    unfold shape
    have hr := root_pos (y ξ)
    field_simp
    ring
  linarith only [congrArg (D.N ξ * ·) hi]

namespace Datum.Well
variable {D : Datum g} (w : D.Well)

theorem scale_equation :
    w.l * ⟪core w.a,D.mulN (Shape w.a)⟫_ℝ + w.ε * ⟪core w.a,w.r⟫_ℝ = 0 := by
  rw [← core_balance,core,inner_sub_left,(multSlope_ae w.a).symm,real_inner_comm w.r (Shape _)]
  linarith only [w.tie,w.balance]

end Datum.Well
end HeatSelection.Switch
