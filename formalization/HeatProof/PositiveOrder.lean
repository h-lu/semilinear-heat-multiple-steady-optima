module

public import HeatProof.IncreasingClock

/-!
# Ordering the central segments of crossing optimal trajectories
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


theorem goal_up : 0 < position (h.h.dynamics h.goal) := by
  apply h.flat.up _ h.goal_energy.ge h.goal_vel
  simpa only [flight_zero] using h.behind.inside 0 le_rfl

theorem Frame.faster {h : P.Prepared w} (i : h.Frame T X) (j : h.Frame T Y)
    (he : 0 < h.value T Y) (hh : h.value T Y < h.value T X) :
    h.Faster T X Y position 0 := by
  intro s hs t ht
  rw [add_zero,sub_zero] at hs ht
  apply h.flat.faster (i.leg.inside s hs) (j.leg.inside t ht) _ _
    (i.rising (he.trans hh) hs)
  · rw [j.conserve ht];exact he.le
  rw [j.conserve ht,i.conserve hs]
  exact hh

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem below_zero (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u < 0) :
    ∀ᶠ n in atTop, 0 < h.value (F n) (Z n) := by
  filter_upwards [(i.left_lim hu).fst_nhds.eventually_le_const hs] with n hn
  exact ((i.frame n).cross hn).1

theorem regular_positive (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u)
    (hv : ∀ n, (W n 0).1 = u) (hr : (h.trace u).2 ≠ 0) (hs : h.sigma u < 0)
    (hn : ∀ᶠ n in atTop, h.value (F n) (W n) < h.value (F n) (Z n)) : False := by
  have hk : BoundedBy u K := hu 0 ▸ (i.frame 0).best.state
  have hi := h.trace_incoming hk
  apply i.regular_clock (A := 0) (M := 2) (p := position) j hu hv hr le_rfl
    (by norm_num) (hn.mono fun n hh => hh.ne')
  · filter_upwards [hn,j.below_zero hv hs] with n hh he
    exact (i.frame n).faster (j.frame n) he hh
  · exact Eventually.of_forall fun _ _ _ => h.flat.position_measures _ _
  · rw [flight_zero]
    exact h.flat.up hi.inside hi.energy.ge ((hi.left hs.le).lt_of_ne hr.symm)
  rw [neg_zero,flight_zero]
  exact h.goal_up

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
