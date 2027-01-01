module

public import HeatProof.BranchSlope

/-!
The coordinate flow of the invariant heat graph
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


def flight (x : Spectral.Phase) (t : ℝ) : Spectral.Phase :=
  w.unchart (coords D (h.planeLift.path (w.chart x) t))

@[simp] theorem flight_zero (x : Spectral.Phase) : h.flight x 0 = x := by
  rw [flight,← Sheet.lift,Sheet.project,w.unchart_chart h.head]

theorem lift_flight (x : Spectral.Phase) (t : ℝ) :
    h.restore (h.flight x t) = h.planeLift.path (w.chart x) t := by
  rw [restore,flight,w.chart_unchart h.head,h.planeLift.on_sheet (h.planeLift.entire _)]

theorem flight_add (x : Spectral.Phase) (s t : ℝ) :
    h.flight (h.flight x s) t = h.flight x (s+t) := by
  rw [flight,flight,w.chart_unchart h.head,h.planeLift.invariant (h.planeLift.entire _)]
  rfl

theorem flight_fixed (i : Bool) (t : ℝ) :
    h.flight (w.location i,0) t = (w.location i,0) := by
  have hr : h.planeLift.path (w.chart (w.location i,0)) = fun _ => w.point i := by
    refine h.planeLift.unique (h.planeLift.entire _)
      ⟨Arc.stationary (h.fit.steady i),Growth.constant h.planeLift.pos.le _⟩ ?_
    rw [← Sheet.lift,Sheet.project,w.chart_site]
    rfl
  rw [flight,hr,← show w.chart (w.location i,0) = coords D (w.point i) from w.chart_site i,
    w.unchart_chart h.head]

theorem flight_deriv (x : Spectral.Phase) (t : ℝ) :
    HasDerivAt (h.flight x) (h.dynamics (h.flight x t)) t := by
  have he := w.unchart.hasFDerivAt.comp_hasDerivAt t
    (h.planeLift.evolves (h.planeLift.entire (w.chart x)) t)
  rw [dynamics,flight,w.chart_unchart h.head]
  exact he

theorem flight_cont (x : Spectral.Phase) : Continuous (h.flight x) :=
  continuous_iff_continuousAt.mpr fun t => (h.flight_deriv x t).continuousAt

theorem flight_bound (x y : Spectral.Phase) (t : ℝ) :
    ‖h.flight x t-h.flight y t‖ ≤
      18*‖coords D‖*d.coeff δ * ‖x-y‖ * Real.exp (δ*|t|) := by
  rw [flight,flight,← map_sub,← map_sub]
  have hj := h.planeLift.path_bound (w.chart x) (w.chart y) t
  rw [← map_sub] at hj
  have hc := zero_le_one.trans (d.coeff_large h.planeLift.pos)
  apply (w.unchart_size h.first h.second _).trans
  apply (mul_le_mul_of_nonneg_left ((coords D).le_opNorm _) (by norm_num : (0:ℝ) ≤ 3)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
    (by norm_num : (0:ℝ) ≤ 3)).trans
  linarith only [mul_le_mul_of_nonneg_left (w.chart_size h.length (x-y))
    (show 0 ≤ ‖coords D‖*d.coeff δ*Real.exp (δ*|t|) by positivity)]


end Datum.Bounds.Patch
end HeatSelection.Switch
