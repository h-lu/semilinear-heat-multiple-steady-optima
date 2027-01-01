module

public import HeatProof.ShiftCorrection

/-!
# Positive propagation under the exact finite-window defect inequalities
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
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}
    {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


namespace Defect
variable {e : ℝ} (h : D.Defect (Icc a b) Y R f j e)
include h

theorem corrected (p : Mode g) (he : 0 ≤ e) (hd : 0 < d)
    (hh : ∀ t ∈ Icc a b, extra g e • D.buffer ≤ run (-p.rate) d a p.φ t) :
    D.Cooperative (Icc a b) (Y+D.supplement p a d e) (R+fun _ => e • D.buffer)
      (f+fun _ => extra g e • ones g) (j+fun _ => e • ones g) := by
  have hs := (rest_forward (S := Icc a b) D.buffer_graph (extra g e)).sub
    (mode_motion p a (2*d))
  rw [sub_zero] at hs
  refine ⟨ForwardAdd h.state hs,ReverseAdd h.price (rest_reverse D.buffer_graph _),
    fun t ht => ?_,fun t ht => ?_⟩
  · rw [Pi.add_apply,map_add,Pi.add_apply]
    apply (add_le_add (h.control t ht) le_rfl).trans
    rw [add_assoc]
    exact add_le_add le_rfl (D.buffer_order he)
  exact (h.feedback t ht).mono (add_le_of_nonpos_right (D.supplement_le p hd (hh t ht)).2) le_rfl

theorem propagate (p : Mode g) (he : 0 ≤ e) (hd : 0 < d)
    (hh : ∀ t ∈ Icc a b, extra g e • D.buffer ≤ run (-p.rate) d a p.φ t)
    (hc : 0 ≤ c) (ha : (2*d) • p.φ ≤ Y a+c • D.Y) (hb : 0 ≤ R b+c • D.P) :
    ∀ t ∈ Icc a b, run (-p.rate) d a p.φ t ≤ Y t+c • D.Y := by
  obtain ⟨M,hM,hm⟩ := h.floor
  have hj := (h.corrected p he hd hh).offset_axis hc
  have h₁ : 0 ≤ Y a+D.supplement p a d e a+c • D.Y := by
    rw [supplement,Pi.sub_apply,run_start,
      show ∀ u v z w : H g, u+(v-z)+w=(u+w-z)+v from fun _ _ _ _ => by abel]
    exact add_nonneg (sub_nonneg.mpr ha)
      (scale_nonneg (by unfold extra;positivity) D.buffer_nonneg)
  have h₂ : 0 ≤ R b+e • D.buffer+c • D.P := by
    rw [add_right_comm]
    exact add_nonneg hb (scale_nonneg he D.buffer_nonneg)
  have hz : 0 ≤ D.threshold • D.mulN D.Y := by
    apply scale_nonneg D.threshold_pos.le
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [D.mulN_ae D.Y,D.Y_pos] with ξ hξ hx
    rw [hξ]
    exact mul_nonneg (D.pos ξ) hx.le
  have hi := hj.from_source h₁ h₂ hM (fun t ht => (hm t ht).trans
    (le_add_of_nonneg_right (scale_nonneg hc hz)))
  intro t ht
  have hh' : 0 ≤ Y t + D.supplement p a d e t + c • D.Y := hi.1 _ ht
  rw [add_right_comm] at hh'
  exact (le_neg.mpr (D.supplement_le p hd (hh t ht)).1).trans (neg_le_iff_add_nonneg.mpr hh')

end Defect

theorem positive_step (D : Datum g) (p : Mode g) (a b : ℝ) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Y R f j : Path g} {c : ℝ}, D.Defect (Icc a b) Y R f j e →
      0 ≤ c → (2*d) • p.φ ≤ Y a+c • D.Y → 0 ≤ R b+c • D.P →
      ∀ t ∈ Icc a b, run (-p.rate) d a p.φ t ≤ Y t+c • D.Y := by
  obtain ⟨e,he,hh⟩ := D.buffer_small p a b hd
  exact ⟨e,he,fun h => h.propagate p he.le hd hh⟩

end Datum
end HeatSelection.Switch
