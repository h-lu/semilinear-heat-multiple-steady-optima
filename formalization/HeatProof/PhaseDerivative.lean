module

public import HeatProof.LinearVariation

/-!
# Derivative estimates in the coordinates aligned with the two steady states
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


def jacobian (x : Spectral.Phase) :=
  w.unchart.comp ((h.jet.linear (w.chart x)).comp w.chart)

theorem dynamics_deriv (x : Spectral.Phase) : HasFDerivAt h.dynamics (h.jacobian x) x :=
  w.unchart.hasFDerivAt.comp x ((h.jet.reduced_deriv _).comp x w.chart.hasFDerivAt)

def curvatureBound := ‖w.unchart‖*(h.jet.modulus*‖w.chart‖)*‖w.chart‖

theorem curvature_nn : 0 ≤ h.curvatureBound := by
  have := h.jet.modulus_nn
  unfold curvatureBound
  positivity

theorem jacobian_lip (x y : Spectral.Phase) :
    ‖h.jacobian x-h.jacobian y‖ ≤ h.curvatureBound*‖x-y‖ := by
  have he : h.jacobian x-h.jacobian y = w.unchart.comp
      ((h.jet.linear (w.chart x)-h.jet.linear (w.chart y)).comp w.chart) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [jacobian,sub_apply,ContinuousLinearMap.comp_apply,map_sub]
  have hi := h.jet.linear_diff (w.chart x) (w.chart y)
  rw [← map_sub w.chart] at hi
  have hh := hi.trans (mul_le_mul_of_nonneg_left (w.chart.le_opNorm _) h.jet.modulus_nn)
  rw [he]
  apply (w.unchart.opNorm_comp_le _).trans
  apply (mul_le_mul_of_nonneg_left (((h.jet.linear (w.chart x)-h.jet.linear (w.chart y)).opNorm_comp_le
    w.chart).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (norm_nonneg _)).trans_eq
  unfold curvatureBound
  ring

theorem Flat.jacobian_close {h : Patch m w d a δ} {η : ℝ} (u : h.Flat η)
    (x : Spectral.Phase) : ‖h.jacobian x-nilpotent‖ ≤ η := by
  apply ((h.dynamics_deriv x).sub nilpotent.hasFDerivAt).le_of_lip' u.pos.le
  filter_upwards with y
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,← map_sub]
  exact u.difference _ _

end Datum.Bounds.Patch
end HeatSelection.Switch
