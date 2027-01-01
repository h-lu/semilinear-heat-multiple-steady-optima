module

public import HeatProof.HalfFlights

/-!
# Steady limits of the selected shadows in the Dirichlet phase space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


def destination (u : H g) := decide (h.sigma u ≤ -w.d)

theorem destination_true : h.destination u = true ↔ h.sigma u ≤ -w.d := by simp [destination]

theorem destination_false : h.destination u = false ↔ -w.d < h.sigma u := by simp [destination]

theorem shadow_in (hu : BoundedBy u K) :
    Tendsto (h.h.shadow (h.trace u)) atTop (𝓝 (w.point (h.destination u))) := by
  apply h.h.shadow_tendsto
  have ht : h.h.Incoming (h.h.flight (h.trace u) 0) := by
    rw [flight_zero];exact h.trace_incoming hu
  cases hh : h.destination u
  · exact (h.ahead hu).goes_zero h.flat ht (by rw [flight_zero];exact h.destination_false.mp hh)
  exact (h.ahead hu).goes_left h.flat ht (by rw [flight_zero];exact h.destination_true.mp hh)

theorem shadow_out : Tendsto (h.h.shadow h.goal) atBot (𝓝 (w.point false)) := by
  apply h.h.shadow_tendsto
  exact h.behind.from_zero h.flat (by rw [flight_zero];exact h.goal_energy)
    (by rw [flight_zero];exact h.goal_pos) (by rw [flight_zero];exact h.goal_vel)

def error (P : Settings D K) (t : ℝ) :=
  tracker P.b P.d P.δ P.a P.τ * Real.exp (-P.τ*|t|)

theorem error_lim (P : Settings D K) {F : Filter ℝ} (ht : Tendsto abs F atTop) :
    Tendsto (error P) F (𝓝 0) := by
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop P.tpos)).const_mul (tracker P.b P.d P.δ P.a P.τ)
  unfold error
  simpa only [neg_mul,Function.comp_def,mul_zero] using he

end Prepared

end Settings

end Datum
end HeatSelection.Switch
