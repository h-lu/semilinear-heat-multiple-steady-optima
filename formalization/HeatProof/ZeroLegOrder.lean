module

public import HeatProof.CalibratedRay

/-!
# Order and velocity on the two branches of the zero level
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

variable {η c : ℝ} (u : h.Flat η)
include u


theorem fixed_velocity (hs : s ∈ S) (he : h.energy (z s) = 0) (hv : (z s).2 = 0)
    (t : ℝ) : (z t).2 = 0 := by
  have hh := u.above (l.pos_le hs) (l.vel_le hs) he.ge
  rw [hv,abs_zero,mul_zero,abs_nonpos_iff,wellsProduct,mul_eq_zero] at hh
  rcases hh with hl|hl
  · rw [l.fixed (s := s) (i := false) (Prod.ext hl hv)]
  rw [l.fixed (s := s) (i := true) (Prod.ext (eq_neg_of_add_eq_zero_left hl) hv)]

theorem zero_order (hs : s ∈ S) (he : h.energy (z s) = 0) :
    (0 ≤ (z s).2 → MonotoneOn (fun t => (z t).1) S) ∧
    ((z s).2 ≤ 0 → AntitoneOn (fun t => (z t).1) S) := by
  have hf : DifferentiableOn ℝ (fun t => (z t).1) (interior S) := fun t _ =>
    (l.qderiv t).differentiableAt.differentiableWithinAt
  constructor
  · intro hv
    apply monotoneOn_of_deriv_nonneg l.convex l.cont.fst.continuousOn hf
    intro t ht
    have hh := interior_subset ht
    rw [(l.qderiv t).deriv]
    by_contra! hc
    have hn := (u.direction (l.pos_le hh) (l.vel_le hh)
      ((l.conserve hh hs).trans he).ge).2.mp hc
    obtain ⟨r,hx,hy⟩ := l.convex.isPreconnected.intermediate_value hh hs
      l.cont.snd.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,hv⟩)
    exact hn.ne (l.fixed_velocity u hx ((l.conserve hx hs).trans he) hy t)
  intro hv
  apply antitoneOn_of_deriv_nonpos l.convex l.cont.fst.continuousOn hf
  intro t ht
  have hh := interior_subset ht
  rw [(l.qderiv t).deriv]
  by_contra! hc
  have hn := (u.direction (l.pos_le hh) (l.vel_le hh)
    ((l.conserve hh hs).trans he).ge).1.mp hc
  obtain ⟨r,hx,hy⟩ := l.convex.isPreconnected.intermediate_value hs hh
    l.cont.snd.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hv,hn.le⟩)
  exact hn.ne' (l.fixed_velocity u hx ((l.conserve hx hs).trans he) hy t)

theorem zero_left (hs : s ∈ S) (ht : t ∈ S) (he : h.energy (z s) = 0) (i : Bool)
    (hx : (z s).1 ≤ w.location i) : (z t).1 ≤ w.location i :=
  le_of_not_gt fun hy => he.le.not_gt (l.crossing u hs ht i hx hy)

theorem zero_right (hs : s ∈ S) (ht : t ∈ S) (he : h.energy (z s) = 0) (i : Bool)
    (hx : w.location i < (z s).1) : w.location i < (z t).1 :=
  lt_of_not_ge fun hy => hx.not_ge (l.zero_left u ht hs ((l.conserve ht hs).trans he) i hy)

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
