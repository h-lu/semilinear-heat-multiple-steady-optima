module

public import HeatProof.EqualLeadingRates

/-!
# One fixed target and pair of rates for each admissible parameter pair
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable (D : Datum g)


def betaCap (ε : ℝ) := D.drop.choose * ε^2

theorem cap_pos (he : 0 < ε) : 0 < D.betaCap ε :=
  mul_pos D.drop.choose_spec.1 (sq_pos_of_pos he)

def select (ε β : ℝ) : Tuning g := by
  classical
  exact if h : D.Range ε β then h.well.choose.tuning else ⟨0,0,0,0⟩

variable {D} {ε₀ : ℝ}

theorem range_of_in (h₀ : ε₀ ≤ 1) (h : InRange ε₀ D.betaCap ε β) :
    D.Range ε β := ⟨h.1,h.2.1.le.trans h₀,h.2.2.1,h.2.2.2⟩

theorem select_eq (h : D.Range ε β) :
    ∃ w : D.Well, w.ε = ε ∧ w.β = β ∧ D.select ε β = w.tuning :=
  ⟨h.well.choose,h.well.choose_spec.1,h.well.choose_spec.2,by rw [select,dite_eq_left h]⟩

theorem joint_third (D : Datum g) (h₀ : ε₀ ≤ 1) : Third ε₀ D.betaCap D.select := by
  intro η hη
  obtain ⟨δ,hδ,hh⟩ := D.share_small hη
  refine ⟨δ,hδ,?_⟩
  intro ε β h he _
  obtain ⟨w,hw,_,ht⟩ := select_eq (range_of_in h₀ h)
  rw [ht]
  exact hh _ (hw.trans_lt he)

end Datum
end HeatSelection.Switch
