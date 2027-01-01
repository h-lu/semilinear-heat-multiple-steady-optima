module

public import HeatProof.BendClock

/-!
# An interval clock valid across the point where the position turns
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

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l


variable {η V : ℝ} (u : h.Flat η)
include u

theorem bend_clock (j : h.TightTurn r) (he : V < 0) (hs : s ≤ t)
    (hv : ∀ a ∈ Icc s t, h.energy (z a) = V ∧ InCone m r (z a)) :
    ClockBound s t (w.rate false) h.bendConstant (h.normalization false*(-V))
      (h.velocity false (z s)) (h.velocity false (z t)) := by
  apply read_interval hs (mul_pos (u.norm_pos _) (neg_pos.mpr he)) (l.observe (h.velocity false))
  intro a ha
  rw [← (hv _ ha).1]
  exact j.read u (hv _ ha).2 ((hv _ ha).1.trans_lt he)

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
