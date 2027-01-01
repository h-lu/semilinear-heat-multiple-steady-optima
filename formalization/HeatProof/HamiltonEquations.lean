module

public import HeatProof.PatchLandscape

/-!
# Hamilton's equations in the chart adapted to the two wells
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


def grad (x : Spectral.Phase) := (h.fit.toValid.gradient (w.chart x)).comp w.chart

theorem energy_deriv (hx : ‖x‖ ≤ h.extent) : HasFDerivAt h.energy (h.grad x) x :=
  (h.fit.toValid.derivative (h.inside_chart hx)).comp x w.chart.hasFDerivAt

theorem forward (x : Spectral.Phase) : w.chart (h.dynamics x) = h.planeLift.reduced (w.chart x) :=
  w.chart_unchart h.head _

theorem hamilton_eq (x y : Spectral.Phase) :
    h.grad x y = h.density x*((h.dynamics x).1*y.2-(h.dynamics x).2*y.1) := by
  rw [grad,ContinuousLinearMap.comp_apply,h.fit.toValid.gradient_area,← h.forward x,density]
  obtain ⟨r,s⟩ := y
  have he (u : Spectral.Phase) : w.chart u =
      (u.1*w.heading.1,u.1*w.heading.2+u.2) := w.chart_apply _ _
  rw [he (h.dynamics x),he (r,s)]
  dsimp
  ring

theorem box (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) :
    ‖(q,v)‖ ≤ h.extent := max_le hq hv

theorem energy_v (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) :
    HasDerivAt (fun t => h.energy (q,t)) (h.density (q,v)*(h.dynamics (q,v)).1) v := by
  have ht := (h.energy_deriv (h.box hq hv)).comp_hasDerivAt v
    ((hasDerivAt_const v q).prodMk (hasDerivAt_id' v))
  rw [h.hamilton_eq] at ht
  simpa only [Function.comp_def,mul_one,mul_zero,sub_zero] using ht

theorem energy_q (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) :
    HasDerivAt (fun t => h.energy (t,v)) (-(h.density (q,v)*(h.dynamics (q,v)).2)) q := by
  have ht := (h.energy_deriv (h.box hq hv)).comp_hasDerivAt q
    ((hasDerivAt_id' q).prodMk (hasDerivAt_const q v))
  rw [h.hamilton_eq] at ht
  simpa only [Function.comp_def,mul_one,mul_zero,zero_sub,mul_neg] using ht

theorem dynamics_cont : Continuous h.dynamics :=
  w.unchart.continuous.comp (h.planeLift.reduced_cont.comp w.chart.continuous)

theorem density_cont : Continuous h.density :=
  continuous_const.mul (h.fit.toValid.area_cont.comp w.chart.continuous)

theorem density_pos (x : Spectral.Phase) : 0 < h.density x :=
  lt_of_lt_of_le (div_pos D.inertia_pos (by norm_num)) (h.density_range x).1

end Datum.Bounds.Patch
end HeatSelection.Switch
