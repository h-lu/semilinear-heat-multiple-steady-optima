module

public import HeatProof.ForwardPrice

/-!
# Exact classification of the tie between directed scores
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

variable {W : H g → ℝ} {R : ℝ} {a b : Input g} {f j p q : Path g}
include h


theorem destination_price (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R) :
    let z := (w.point (h.destination u)).1
    (W u : EReal) = HeatSelection.d w.task u z + (W z : EReal) := by
  obtain ⟨a,f,hf⟩ := h.calibrated_ray hl hr hu
  have ht := h.calibrated_limit hl hr hu hf
  have hc : (w.point (h.destination u)).1 ∈ critical w.task := by
    cases h.destination u
    · exact h.critical_zero
    exact h.critical_a
  dsimp only
  rw [(hl.ray_price w.model hc hf ht).1,
    ← EReal.coe_add,sub_add_cancel]

theorem tie (hl : ValueLimit w.task W) (ha : BoundedBy w.a K) (hr : R < K)
    (hu : BoundedBy u R) :
    (W u : EReal) = HeatSelection.d w.task u w.a + (W w.a : EReal) ↔ h.sigma u ≤ -w.d := by
  rw [← h.destination_true]
  constructor
  · intro he
    have hi := h.at_destination hl hr hu h.critical_a he
    cases hh : h.destination u
    · rw [hh] at hi
      exact False.elim ((h.reverse_price hl ha).ne hi)
    rfl
  intro he
  have hi := h.destination_price hl hr hu
  rw [he] at hi
  exact hi

theorem strict_score (hl : ValueLimit w.task W) (ha : BoundedBy w.a K) (hr : R < K)
    (hu : BoundedBy u R) :
    (W u : EReal) < HeatSelection.d w.task u w.a + (W w.a : EReal) ↔ -w.d < h.sigma u := by
  rw [lt_iff_le_and_ne,and_iff_right (hl.price_le w.model _ h.critical_a),ne_eq,
    h.tie hl ha hr hu,not_le]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
