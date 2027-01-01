module

public import HeatProof.CutOverlap

/-!
# Two finite-horizon comparisons, including the nontransverse initial case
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

namespace Frame
variable {h} (i : h.Frame T X)
include i


variable {R : ℝ}

theorem regular_estimate (hs : P.first ≤ s)
    (hk : h.h.Entry K P.L P.τ P.θ s R X Y (h.left T X) (h.left U Y))
    (hx : 2*P.speed ≤ |(h.h.dynamics (h.left T X)).1|) :
    EntryBound P.L X Y (h.left T X) (h.left U Y)
      (R + (‖(X 0).1-(Y 0).1‖+|h.value T X-h.value U Y|)/P.e) :=
  h.entry hk hs i.left_room hx

theorem far_estimate (j : h.Frame U Y) (hs : P.last ≤ s)
    (hk : h.h.EndPair P.p K P.L P.τ P.θ (-s) R
      (fun t => X (P.finish w T+t)) (fun t => Y (P.finish w U+t)) (h.right T X) (h.right U Y)) :
    max ‖X (P.finish w T)-Y (P.finish w U)‖ ‖h.right T X-h.right U Y‖ ≤
      R+|h.value T X-h.value U Y|/P.f := by
  have hu := h.exit hk (neg_le_neg hs) i.right_room i.right_speed
    (by rw [i.right_value];exact i.cap) (by rw [j.right_value];exact j.cap)
  rwa [add_zero,add_zero,i.right_value,j.right_value] at hu

theorem compare_regular (j : h.Frame U Y) (hs : P.first ≤ s) (ht : s ≤ P.overlap w T U)
    (hr : P.R/2 < ‖h.left T X‖) :
    EntryBound P.L X Y (h.left T X) (h.left U Y)
      (P.remote s+(‖(X 0).1-(Y 0).1‖+|h.value T X-h.value U Y|)/P.e) :=
  i.regular_estimate hs (i.entry j (P.first_pos.le.trans hs) ht) (i.left_speed hr)

theorem compare_angle (j : h.Frame U Y) (hs : P.length ≤ s) (ht : s ≤ P.overlap w T U)
    (hx : ‖h.left T X‖ ≤ P.R) (hy : ‖h.left U Y‖ ≤ P.R) :
    EntryBound P.L X Y (h.left T X) (h.left U Y)
      (P.remote s + (‖(X 0).1-(Y 0).1‖+|(h.left T X).2-(h.left U Y).2|)/P.angle) :=
  h.angle (i.entry j (P.length_pos.le.trans hs) ht) hs
    (hx.trans h.narrow.within) (hy.trans h.narrow.within)

theorem compare_exit (j : h.Frame U Y) (hs : P.last ≤ s) (ht : s ≤ P.overlap w T U) :
    max ‖X (P.finish w T)-Y (P.finish w U)‖ ‖h.right T X-h.right U Y‖ ≤
      P.remote s+|h.value T X-h.value U Y|/P.f :=
  i.far_estimate j hs (i.exit j (P.last_pos.le.trans hs) ht)

end Frame

end Prepared

end Settings

end Datum
end HeatSelection.Switch
