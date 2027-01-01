module

public import HeatProof.CentralPatch

/-!
# The aligned chart in the region where the full PDE is unchanged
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


abbrev extent (_h : Patch m w d a δ) := b.radius d δ a
abbrev planeLift := h.fit.graph
abbrev jet := h.fit.derivative

def restore (x : Spectral.Phase) := h.planeLift.lift (w.chart x)
def dynamics (x : Spectral.Phase) := w.unchart (h.planeLift.reduced (w.chart x))
def energy (x : Spectral.Phase) := h.fit.toValid.energy (w.chart x)
def density (x : Spectral.Phase) := w.heading.1*h.fit.toValid.area (w.chart x)

theorem pos : 0 < h.extent := radius_positive _ _ _ h.fit.positive

include h in
theorem head : 0 < w.heading.1 := lt_of_lt_of_le (by norm_num) h.first

include h in
theorem head_le : w.heading.1 ≤ 2 :=
  (le_abs_self _).trans ((le_max_left _ _).trans h.length)

theorem extent_lt : h.extent < 1/4 := by
  have hh := width_large b d δ
  unfold extent radius
  rw [div_lt_iff₀ (by linarith only [hh])]
  linarith only [hh,h.fit.unit]

theorem scale : w.d < h.extent/8 := h.small

theorem chord_in (hq : |q| ≤ h.extent) : |(-q)| * b.extent ≤ a := by
  have hw := width_large b d δ
  rw [abs_neg]
  unfold extent radius at hq
  rw [le_div_iff₀ (by linarith only [hw])] at hq
  apply le_trans _ hq
  exact mul_le_mul_of_nonneg_left (by
    unfold widthFactor
    linarith only [abs_nonneg (Sheet.smoothFactor d δ)]) (abs_nonneg _)

theorem inside_chart (hx : ‖x‖ ≤ h.extent) : h.fit.toValid.inside (w.chart x) := by
  have hw := width_large b d δ
  have hn := Sheet.Jet.smooth_nn (P := h.planeLift)
  have hm := mul_le_mul_of_nonneg_left (w.chart_size h.length x) hn
  apply hm.trans_lt
  change ‖x‖ ≤ a / widthFactor b d δ at hx
  have ht := (le_div_iff₀ (by linarith only [hw])).mp hx
  unfold widthFactor at ht
  rw [abs_of_nonneg hn] at ht
  rcases (norm_nonneg x).eq_or_lt with hh|hh
  · rw [← hh,mul_zero,mul_zero]
    exact h.fit.positive
  linarith only [ht,mul_pos hh b.extent_pos,hh]

theorem restore_bound (hx : ‖x‖ ≤ h.extent) : PairBound (h.restore x) a :=
  h.fit.toValid.local_bound (h.inside_chart hx)

theorem restore_point (i : Bool) : h.restore (w.location i,0) = w.point i := by
  rw [restore,w.chart_site]
  exact h.fit.lift _

theorem equilibrium (i : Bool) : h.dynamics (w.location i,0) = 0 := by
  rw [dynamics,w.chart_site,h.fit.reduced,map_zero]

theorem density_range (x : Spectral.Phase) :
    D.inertia/4 ≤ h.density x ∧ h.density x ≤ 3*D.inertia := by
  have hh := abs_le.mp ((h.fit.toValid.area_bound (w.chart x)).trans h.area)
  have hp := D.inertia_pos
  unfold density
  constructor
  · have he := mul_le_mul h.first (by linarith only [hh] :
      D.inertia/2 ≤ h.fit.toValid.area (w.chart x)) (half_pos hp).le h.head.le
    linarith only [he]
  have he := mul_le_mul h.head_le (by linarith only [hh] :
    h.fit.toValid.area (w.chart x) ≤ 3*D.inertia/2) (by linarith only [hp,hh]) two_pos.le
  linarith only [he]

end Datum.Bounds.Patch
end HeatSelection.Switch
