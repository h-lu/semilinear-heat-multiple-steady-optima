module

public import HeatProof.TurnEnergy

/-!
# Turning regions for the two ends of a long finite optimum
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


theorem ahead_pos (hu : BoundedBy u K) (hs : 0 < h.sigma u) (ht : 0 ≤ t) :
    0 < (h.h.flight (h.trace u) t).1 := by
  exact (h.ahead hu).zero_right h.flat (s := 0) le_rfl ht
    (by rw [flight_zero];exact (h.trace_incoming hu).energy) false
    (by rw [flight_zero];exact hs)

theorem behind_pos (ht : t ≤ 0) : 0 < (h.h.flight h.goal t).1 := by
  exact h.behind.zero_right h.flat (s := 0) le_rfl ht
    (by rw [flight_zero];exact h.goal_energy) false
    (by rw [flight_zero];exact h.goal_pos)

theorem turns_to_zero (hu : BoundedBy u K) (hs : 0 < h.sigma u) :
    Tendsto (h.h.flight (h.trace u)) atTop (𝓝 0) := by
  have he := h.enter_site hu
  rw [h.destination_false.mpr ((neg_neg_of_pos w.d_pos).trans hs)] at he
  exact he

theorem turn_ends (hu : BoundedBy u K) (hs : 0 < h.sigma u) (hr : 0 < r) :
    ∀ᶠ A in atTop, InCone P.m r (h.h.flight (h.trace u) A) ∧
      InCone P.m r (h.h.flight h.goal (-A)) := by
  have hi := (h.turns_to_zero hu hs).norm
  have hj := (show Tendsto (h.h.flight h.goal) atBot (𝓝 (0:Spectral.Phase)) from h.leave_site).norm
  rw [norm_zero] at hi hj
  filter_upwards [eventually_ge_atTop 0,hi.eventually_le_const hr,
    tendsto_neg_atTop_atBot.eventually (hj.eventually_le_const hr)] with A hA ha hb
  have hx := h.ahead_pos hu hs hA
  have hy := h.behind_pos (neg_nonpos.mpr hA)
  have hz : -A ∈ Iic (0:ℝ) := neg_nonpos.mpr hA
  refine ⟨⟨hx,ha,h.flat.cone_bound ((h.ahead hu).inside A hA) hx ?_⟩,
    hy,hb,h.flat.cone_bound (h.behind.inside _ hz) hy ?_⟩
  · rw [(h.ahead hu).conserve hA (show (0:ℝ) ∈ Ici 0 from le_rfl),flight_zero]
    exact (h.trace_incoming hu).energy.le
  rw [h.behind.conserve hz (show (0:ℝ) ∈ Iic 0 from le_rfl),flight_zero,h.goal_energy]

theorem Frame.on_right {h : P.Prepared w} (i : h.Frame T X) (he : h.value T X < 0)
    (ht : t ∈ P.zone w T) : 0 < (h.phase T X t).1 := by
  by_contra! hx
  have hh := i.leg.crossing h.flat ht i.stop false hx i.right_pos
  rw [i.conserve ht] at hh
  exact he.not_ge hh.le

end Prepared

end Settings

end Datum
end HeatSelection.Switch
