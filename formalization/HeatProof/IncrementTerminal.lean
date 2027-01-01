module

public import HeatProof.IncrementBound

/-!
# A lower boundary condition for the normalized adjoint in the late part of a fixed window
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
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}

namespace Increment
variable (i : w.Increment K T X Y)
include i


open Bounds

theorem late_lower (ht : b+2 ≤ T) (hb : 1 ≤ b) (hM : 0 ≤ M)
    (hm : ∀ r ∈ Icc (b-1) (b+2), ‖deltaPath z X Y r‖ ≤ M) (hc : 0 ≤ C)
    (hy : ∀ r ∈ Icc b (b+1), BoundedBy (Y r).2 C) :
    -(2*(sourceFactor D C*smoothSize g M (Variation.coefficient D K*M))) • D.buffer ≤
      (deltaPath z X Y b).2 := by
  have hi : Icc b (b+1) ⊆ Icc 0 T := Icc_subset_Icc (zero_le_one.trans hb)
    (by linarith only [ht])
  have hj := i.backward z hi Subset.rfl (le_add_of_nonneg_right zero_le_one)
  rw [add_sub_cancel_left] at hj
  have hr (r : ℝ) (hs : r ∈ Icc (0:ℝ) 1) : b+1-r ∈ Icc b (b+1) :=
    ⟨by linarith only [hs.2],sub_le_self _ hs.1⟩
  have hl : ContinuousOn (backwards (b+1) (w.loadDiff z X Y)) (Icc 0 1) :=
    (i.load_cont z).comp (continuousOn_const.sub continuousOn_id) (fun r hs => hi (hr r hs))
  have hd : 0 ≤ smoothSize g M (Variation.coefficient D K*M) := by
    have := Variation.coefficient_pos D i.left.nn
    have := nashFactor_pos g
    unfold smoothSize
    positivity
  have hp := sourceFactor_pos D hc
  have hx := unit_from_wall D hj hl (mul_nonneg (zero_le_one.trans hp) hd) (by
    intro r hs
    exact (i.interior ht hb hM hm (hr r hs)).2.mono (le_mul_of_one_le_left hd hp)) (by
    intro r hs
    exact source_bound i.slim hc (hy _ (hr r hs)) hd (i.interior ht hb hM hm (hr r hs)))
  simpa only [backwards,lastPart,add_sub_cancel_right] using hx

end Increment

end Datum.Well
end HeatSelection.Switch
