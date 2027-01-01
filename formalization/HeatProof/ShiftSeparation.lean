module

public import HeatProof.ShiftTracking

/-!
# Quantitative separation of finite entries near the two steady points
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


open Well

def Separates (P : Settings D K) (C A : ℝ) (w : D.Well) :=
  ∀ h : P.Prepared w, ∀ᶠ T in atTop, ∀ {X Y : ℝ → E g} {r : ℝ},
    h.Frame T X → h.Frame T Y → 0 < r → P.remote (P.span w T) ≤ r →
    ‖h.left T X‖ ≤ P.R → ‖h.left T Y‖ ≤ P.R →
    ones g ≤ (deltaPath r⁻¹ X Y 0).1 → BoundedBy (deltaPath r⁻¹ X Y 0).1 C →
    r*A < ‖h.left T X-h.left T Y‖

theorem separation {C : ℝ} (hc : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ForSmall (P.Separates C A) := by
  obtain ⟨B,hB,ε,hε,hn⟩ := no_fast_shift D P.p P.nn hc (P.shift_pos hc).le P.hpos
  refine ⟨_,P.cutoff_pos B,ε,hε,?_⟩
  intro w hw h
  filter_upwards [hn w hw,(P.span_lim w).eventually (eventually_ge_atTop (max P.length B))]
    with T he ht X Y r i j hr hh hx hy hu hv
  obtain ⟨hs,ht⟩ := max_le_iff.mp ht
  have hi : w.Increment K T X Y := ⟨i.best.toShot,j.best.toShot,h.slim⟩
  obtain ⟨t,hq,hv'⟩ := he hi hu hv
  have hj := i.entry j (P.length_pos.le.trans hs) (show P.span w T ≤ P.overlap w T T from
    le_min le_rfl le_rfl)
  by_contra! hd
  have hp := h.prefix_bound hr hh hs hj hx hy hv (hd.trans
    (mul_le_of_le_one_right hr.le (P.cutoff_le hB.le)))
  apply hv'.not_ge
  rcases le_total t P.L with hl|hl
  · exact delta_le hr ((hp.1 t ⟨hq.1,hl⟩).trans
      (mul_le_mul_of_nonneg_left (P.shift_large hc hl) hr.le))
  exact h.tail_bound hr hc hh hj hp hd ⟨hl,by linarith only [hq.2,ht,P.lpos]⟩ hq.2

end Settings

end Datum
end HeatSelection.Switch
