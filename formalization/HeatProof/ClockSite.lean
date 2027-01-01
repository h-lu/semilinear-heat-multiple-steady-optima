module

public import HeatProof.ClockMargins

/-!
# Shared unit windows arbitrarily close to the destination stationary point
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


theorem enter_site (hu : BoundedBy u K) :
    Tendsto (h.h.flight (h.trace u)) atTop (𝓝 (w.location (h.destination u),0)) := by
  have ht : h.h.Incoming (h.h.flight (h.trace u) 0) := by
    rw [flight_zero];exact h.trace_incoming hu
  cases hh : h.destination u
  · exact (h.ahead hu).goes_zero h.flat ht (by rw [flight_zero];exact h.destination_false.mp hh)
  exact (h.ahead hu).goes_left h.flat ht (by rw [flight_zero];exact h.destination_true.mp hh)

theorem leave_site :
    Tendsto (h.h.flight h.goal) atBot (𝓝 (w.location false,0)) :=
  h.behind.from_zero h.flat (by rw [flight_zero];exact h.goal_energy)
    (by rw [flight_zero];exact h.goal_pos) (by rw [flight_zero];exact h.goal_vel)

def windowFactor (P : Settings D K) := 1+P.flightFactor*Real.exp P.δ

theorem windowFactor_pos (P : Settings D K) : 0 < windowFactor P := by
  have := P.flightFactor_nn
  unfold windowFactor
  positivity

theorem Frame.window {h : P.Prepared w} (i : h.Frame T X) (b : Bool)
    (hs : ‖h.phase T X s-(w.location b,0)‖ ≤ r/windowFactor P) (ht : t ∈ Icc s (s+1)) :
    ‖h.phase T X t-(w.location b,0)‖ ≤ r := by
  have hh := h.h.flight_bound (h.phase T X s) (w.location b,0) (t-s)
  rw [i.leg.recover,h.h.flight_fixed] at hh
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_right P.dpos.le
    (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)];linarith only [ht.2] : |t-s| ≤ 1))
  refine hh.trans ((mul_le_mul_of_nonneg_left he (mul_nonneg P.flightFactor_nn
    (norm_nonneg _))).trans ?_)
  rw [le_div_iff₀ (windowFactor_pos P)] at hs
  unfold windowFactor at hs
  change P.flightFactor * _ * _ ≤ _
  linarith only [hs,norm_nonneg (h.phase T X s-(w.location b,0))]

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem nearing (hu : ∀ n, (Z n 0).1 = u) (hr : 0 < r) :
    ∀ᶠ s in atTop, ∀ᶠ n in atTop, ∀ t ∈ Icc (P.L+s) (P.L+s+1),
      ‖h.phase (F n) (Z n) t-(w.location (h.destination u),0)‖ ≤ r := by
  have hk : BoundedBy u K := hu 0 ▸ (i.frame 0).best.state
  let y := (w.location (h.destination u), (0 : ℝ))
  have hh := ((h.enter_site hk).sub_const y).norm
  rw [show (w.location (h.destination u), (0 : ℝ)) = y from rfl,sub_self,norm_zero] at hh
  filter_upwards [hh.eventually_lt_const (div_pos hr (windowFactor_pos P))] with s hs
  filter_upwards [((i.enter_lim hu s).sub_const y).norm.eventually_le_const hs] with n hn
  exact fun _ ht => (i.frame n).window _ hn ht

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
