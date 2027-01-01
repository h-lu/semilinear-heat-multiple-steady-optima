module

public import HeatProof.StrictNecessary

/-!
# The one-well turnpike and its two state-only characterizations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

theorem theorem_1_2 (P : Problem g) (h : Model P) (hS : (optima P).Finite) :
    (OneWell P ↔ AllTests P) ∧
    (ExponentialDistance P ↔ AllTests P) ∧
    (InteriorDistance P ↔ GlobalTests P) := by
  have qualitative : InteriorDistance P ↔ GlobalTests P :=
    ⟨fun hi => hi.globalTests h hS,fun hg => hg.interior h⟩
  have necessary (he : ExponentialDistance P) : AllTests P :=
    ⟨qualitative.mp he.interior,fun _ ha => he.strict h hS ha⟩
  have sufficient (ht : AllTests P) : OneWell P := ht.oneWell h hS
  exact ⟨⟨fun ho => necessary ho.exponential,sufficient⟩,
    ⟨necessary,fun ht => (sufficient ht).exponential⟩,qualitative⟩

end HeatSelection
