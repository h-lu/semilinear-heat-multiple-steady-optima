module

public import HeatProof.PassSpeed

/-!
# Squared speed along the monotone velocity coordinate on a negative level
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u


theorem bend_residual (hx : ‖x‖ ≤ h.extent) :
    |h.accel x^2-(w.rate false)^2*((h.velocity false x)^2-h.normalization false*h.energy x)| ≤
      h.bendError*‖x‖^3 := by
  have hh := h.accel_error (x := x) (y := 0) le_rfl (by rw [norm_zero];exact norm_nonneg x)
  have hz : h.accel 0 = 0 := by
    rw [accel,Function.comp_apply,show h.dynamics 0 = 0 from h.equilibrium false,map_zero]
  rw [hz,Prod.fst_zero,sub_zero,sub_zero,sub_zero] at hh
  have hj : |h.accel x+(w.rate false)^2*x.1| ≤ (4+(w.rate false)^2)*‖x‖ := by
    have hb := u.vector_near false x
    rw [show (w.location false,(0:ℝ)) = 0 from rfl,sub_zero] at hb
    have ha : |h.accel x| ≤ 4*‖x‖ := by
      unfold accel
      rw [Function.comp_apply]
      linarith only [u.velocity_bound false (h.dynamics x),hb]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg (w.rate false)),add_mul]
    exact add_le_add ha (mul_le_mul_of_nonneg_left (norm_fst_le x) (sq_nonneg _))
  have he := u.quadratic_error false hx
  rw [show saddle w false = 0 from rfl,sub_zero,quadratic] at he
  have hk := mul_le_mul_of_nonneg_left (abs_le.mp he).1 (sq_nonneg (w.rate false))
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp he).2 (sq_nonneg (w.rate false))
  rw [bendError]
  apply abs_le.mpr
  constructor <;> linarith only [hk,hl,abs_le.mp (square_diff hh hj)]

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
