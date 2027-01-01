module

public import HeatProof.TurnSpeed

/-!
# Recovery of the phase and ordered accelerations at equal observed velocity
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

namespace Turning
variable {h} {η : ℝ} (j : h.Turning r) (u : h.Flat η)
include j u


theorem accel_larger (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hv : h.velocity false x = h.velocity false y) (hq : y.1 < x.1) :
    h.accel y < h.accel x := by
  have hp := u.phase_bound false (x-y)
  rw [map_sub,hv,sub_self,abs_zero,add_zero,Prod.fst_sub,abs_of_pos (sub_pos.mpr hq)] at hp
  have hh := (h.accel_error hx hy).trans (mul_le_mul_of_nonneg_left hp
    (mul_nonneg h.turnError_nn j.pos.le))
  linarith only [mul_le_mul_of_nonneg_right j.bound (sub_pos.mpr hq).le,abs_le.mp hh,
    mul_pos (sq_pos_of_pos (h.roots false).1.pos) (sub_pos.mpr hq)]

theorem resolve (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    h.Measures (h.velocity false) (4+4/(w.rate false)^2) x y := by
  have hd := u.phase_bound false (x-y)
  rw [Prod.fst_sub,map_sub] at hd
  let s := (w.rate false)^2
  have hs : 0 < s := sq_pos_of_pos (h.roots false).1.pos
  have hl : s*|x.1-y.1| ≤ |h.accel x-h.accel y|+h.turnError*r*‖x-y‖ := by
    have hi := h.accel_error hx hy
    have hh := (abs_abs_sub_abs_le_abs_sub (h.accel x-h.accel y) (s*(x.1-y.1))).trans hi
    rw [abs_mul,abs_of_pos hs] at hh
    linarith only [abs_le.mp hh]
  change ‖x-y‖ ≤ (4+4/s)*(|h.velocity false x-h.velocity false y|+|h.accel x-h.accel y|)
  rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀' hs]
  linarith only [mul_le_mul_of_nonneg_left hd hs.le,hl,
    mul_le_mul_of_nonneg_right (show 4*(h.turnError*r) ≤ s from j.bound) (norm_nonneg (x-y)),
    mul_nonneg hs.le (abs_nonneg (h.accel x-h.accel y)),
    abs_nonneg (h.velocity false x-h.velocity false y)]

end Turning

end Datum.Bounds.Patch
end HeatSelection.Switch
