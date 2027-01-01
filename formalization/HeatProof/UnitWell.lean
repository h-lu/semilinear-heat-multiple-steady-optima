module

public import HeatProof.StationaryScale

/-!
# Stationary variables normalized by the nonzero control norm
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


def u := w.d⁻¹ • w.b
def A := w.d⁻¹ • w.a
def R := w.d⁻¹ • w.r
def H₂ := w.d⁻¹ • Shape w.a

theorem u_norm : ‖w.u‖ = 1 := by
  rw [u,norm_smul_of_nonneg (inv_nonneg.mpr w.d_pos.le)]
  exact inv_mul_cancel₀ w.d_pos.ne'

theorem unscale_u : w.d • w.u = w.b := smul_inv_smul₀ w.d_pos.ne' _
theorem unscale_a : w.d • w.A = w.a := smul_inv_smul₀ w.d_pos.ne' _
theorem unscale_r : w.d • w.R = w.r := smul_inv_smul₀ w.d_pos.ne' _
theorem unscale_h : w.d • w.H₂ = Shape w.a := smul_inv_smul₀ w.d_pos.ne' _

theorem A_norm : ‖w.A‖ ≤ size g := by
  rw [A,norm_smul_of_nonneg (inv_nonneg.mpr w.d_pos.le),inv_mul_le_iff₀ w.d_pos,mul_comm]
  exact w.norm_le

theorem A_sup : BoundedBy w.A (size g) := by
  filter_upwards [w.bounded,Lp.coeFn_smul w.d⁻¹ w.a] with ξ h he
  rw [A,he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr w.d_pos),
    inv_mul_le_iff₀ w.d_pos,mul_comm]
  exact h

theorem H₂_norm : ‖w.H₂‖ ≤ size g := by
  rw [H₂,norm_smul_of_nonneg (inv_nonneg.mpr w.d_pos.le),inv_mul_le_iff₀ w.d_pos,mul_comm]
  exact (shape_norm w.a).trans w.norm_le

theorem a_repr : w.A = transfer D.hg w.u - w.ε • greenMap D.hg w.H₂ := by
  rw [A,D.static_eq.mp w.state,smul_sub,u,H₂,map_smul,map_smul,smul_comm w.d⁻¹]

theorem close : ‖w.A - transfer D.hg w.u‖ ≤ w.ε * size g := by
  rw [w.a_repr,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul_of_nonneg w.ep.le]
  exact mul_le_mul_of_nonneg_left ((green_norm D.hg _).trans w.H₂_norm) w.ep.le

theorem unit_tie :
    1 + w.β*‖observe g w.A‖^2 = w.l*(D.moment w.A-D.moment w.H₂) := by
  have he := w.tie
  rw [D.readout_eq,← w.unscale_h,← w.unscale_a,map_smul,norm_smul_of_nonneg w.d_pos.le,
    D.moment_smul,D.moment_smul] at he
  apply mul_left_cancel₀ (sq_pos_of_pos w.d_pos).ne'
  linarith only [he]

theorem near_axis : 1 ≤ D.threshold * D.moment w.A := by
  have h := mul_le_mul_of_nonneg_left (D.moment_nonneg w.H₂) w.l_pos.le
  linarith only [h,mul_nonneg w.bp.le (sq_nonneg ‖observe g w.A‖),w.unit_tie,
    mul_le_mul_of_nonneg_right w.l_lt.le (D.moment_nonneg w.A)]

end Datum.Well
end HeatSelection.Switch
