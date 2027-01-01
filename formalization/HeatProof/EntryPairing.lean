module

public import HeatProof.LiftIncrement

/-!
# Pairing of normalized central increments issued from one initial state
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


def driftFull (w : D.Well) (r : ℝ) :=
  w.params.drift (P.ballSize w) (P.L+r) (P.rise (r+1))
    (smoothSize g (P.rise (r+1)) (w.params.lipRadius (P.ballSize w)*P.rise (r+1)))

def driftLocal (w : D.Well) (r : ℝ) := w.params.drift 1 r (P.rise r) (P.rise r)

namespace Prepared
variable {P} (h : P.Prepared w)

open Params
namespace CommonStart
variable {h} (i : h.CommonStart T X U Y) {V : ℝ} {Z : ℝ → E g} (j : h.CommonStart V Z U Y)
include i j

theorem pair_tracking (hr : 0 ≤ r) (ht : r ≤ P.span w T) (hv : r ≤ P.span w V) :
    |symp (h.lifted T X U Y r) (h.lifted V Z U Y r)-
      symp (h.actual T X Y r) (h.actual V Z Y r)| ≤ P.pairingError r := by
  apply (symp_diff _ _ _ _).trans
  apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (i.defect ⟨hr,ht⟩) two_pos.le)
    (j.lifted_le hr) (norm_nonneg _) (mul_nonneg two_pos.le (P.fall_pos _).le))
    (mul_le_mul (mul_le_mul_of_nonneg_left (i.actual_le ⟨hr,ht⟩) two_pos.le)
    (j.defect ⟨hr,hv⟩) (norm_nonneg _) (mul_nonneg two_pos.le (P.rise_pos _).le))).trans_eq
  rw [pairingError]
  ring

theorem pair_start (hr : 0 ≤ r) (ht : r+1 ≤ P.span w T) (hv : r+1 ≤ P.span w V) :
    |symp (h.actual T X Y r) (h.actual V Z Y r)| ≤
      P.driftFull w r*((h.left T X).2+(h.left V Z).2) := by
  have hp := add_nonneg hr zero_le_one
  exact (i.one.tube_long ht).from_start (j.one.tube_long hv) (i.two.tube_long (ht.trans i.spans))
    (add_nonneg P.lpos.le hr) (le_max_left _ _) (P.rise_pos _).le
    i.positive j.positive i.same j.same
    (by rw [add_assoc];exact i.early ⟨hp,ht⟩) (by rw [add_assoc];exact j.early ⟨hp,hv⟩)

theorem pair_lift (hr : 0 ≤ r) (ht : r ≤ P.span w T) (hv : r ≤ P.span w V) :
    |symp (h.lifted T X U Y r) (h.lifted V Z U Y r)-
      symp (h.lifted T X U Y 0) (h.lifted V Z U Y 0)| ≤
      P.driftLocal w r*((h.left T X).2+(h.left V Z).2) :=
  (i.one.shadow_tube ht).paired (j.one.shadow_tube hv) (i.two.shadow_tube (ht.trans i.spans))
    hr le_rfl (P.rise_pos _).le (P.rise_pos _).le i.positive j.positive (i.near r) (j.near r)

theorem pairing (hr : 0 ≤ r) (ht : r+1 ≤ P.span w T) (hv : r+1 ≤ P.span w V) :
    |symp (h.lifted T X U Y 0) (h.lifted V Z U Y 0)| ≤ P.pairingError r+
      (P.driftFull w r+P.driftLocal w r)*((h.left T X).2+(h.left V Z).2) := by
  have hh : r ≤ r+1 := le_add_of_nonneg_right zero_le_one
  have ha := abs_le.mp (i.pair_tracking j hr (hh.trans ht) (hh.trans hv))
  have hb := abs_le.mp (i.pair_start j hr ht hv)
  have hc := abs_le.mp (i.pair_lift j hr (hh.trans ht) (hh.trans hv))
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc]

end CommonStart

end Prepared

end Settings

end Datum
end HeatSelection.Switch
