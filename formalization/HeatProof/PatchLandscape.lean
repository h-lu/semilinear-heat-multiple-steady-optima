module

public import HeatProof.PatchDomain

/-!
# Two-sided fourth-order bounds in the aligned central coordinates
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


def wellsProduct (w : D.Well) (q : ℝ) := q*(q+w.d)
def depth (m : Margin b) := floorFactor b*(size g)^2/2+m.coef/4

theorem depth_pos (m : Margin b) : 0 < depth m := by
  have h₁ := floor_pos b
  have h₂ := m.coef_pos
  unfold depth
  positivity

theorem line_inside (hq : |q| ≤ h.extent) :
    h.fit.toValid.inside (coords D (w.chord (-q))) := by
  rw [← w.chart_chord]
  refine h.inside_chart ?_
  rw [Prod.norm_def,norm_zero,Real.norm_eq_abs]
  exact max_le hq h.pos.le

theorem energy_line (hq : |q| ≤ h.extent) :
    -(depth m)*(wellsProduct w q)^2 ≤ h.energy (q,0) ∧
    h.energy (q,0) ≤ -(m.coef/4)*(wellsProduct w q)^2 := by
  have hz : |-q-w.d| ≤ 1 := by
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_of_pos w.d_pos]
    linarith only [hq,h.scale,h.extent_lt]
  have he := h.valid.fits.line_error h.fit (h.chord_in hq) (h.line_inside hq)
  have hu := h.valid.chord_upper hz
  have hl := h.valid.fits.chord_lower (-q)
  have hj := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h.cost (sq_nonneg _)))
  rw [energy,w.chart_chord,wellsProduct,depth]
  constructor <;> linarith only [hj,hu,hl]

theorem residual_size (hq : |q| ≤ h.extent) :
    ‖w.residual (-q)‖ ≤ (3*b.extent^2*w.params.K a) * |wellsProduct w q| := by
  have hh := h.valid.fits.chord_residual h.fit (h.chord_in hq)
  rwa [show -q*(-q-w.d) = wellsProduct w q by unfold wellsProduct;ring] at hh

theorem dynamics_line (hq : |q| ≤ h.extent) :
    ‖h.dynamics (q,0)‖ ≤ (6*‖coords D‖*(3*b.extent^2*w.params.K a)) * |wellsProduct w q| := by
  let Z := w.chord (-q)
  have he : Graph D.ref Z (w.residual (-q)-h.planeLift.field Z) := by
    rw [h.fit.toValid.agree (h.valid.fits.chord_inside (h.chord_in hq))]
    exact w.chord_dynamics _
  rw [dynamics,w.chart_chord]
  apply (w.unchart_size h.first h.second _).trans
  apply (mul_le_mul_of_nonneg_left (h.planeLift.reduced_residual he) (by norm_num : (0:ℝ) ≤ 3)).trans
  linarith only [mul_le_mul_of_nonneg_left (h.residual_size hq) (norm_nonneg (coords D))]

end Datum.Bounds.Patch
end HeatSelection.Switch
