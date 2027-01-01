module

public import HeatProof.DirectionalHeat

/-!
# Order on full-line limits of the reference state and shifted adjoint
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
variable (D : Datum g) {x y : H g} {s r t c a b : ℝ} {X : ℝ → E g} {R : Path g}


variable {D} {Y L : Path g} {S : Set ℝ}

theorem reference_state (h : D.reference.Motion S X) :
    Forward S (firstPart X) (inside D.hg ∘ lastPart X) := by
  have he : D.reference.drive ∘ X = inside D.hg ∘ lastPart X := by
    funext r
    simp [Params.drive,reference,lastPart]
  rw [← he]
  exact fun _ _ hi ht => h.state hi ht

theorem reference_adjoint (h : D.reference.Motion S X) :
    Reverse S (lastPart X) (D.feedback ∘ firstPart X) := by
  have he : D.reference.load ∘ X = D.feedback ∘ firstPart X := by
    funext r
    simp [Params.load,reference,feedback,firstPart]
  rw [← he]
  exact fun _ _ hi ht => h.adjoint hi ht

theorem feedback_nonneg (h : 0 ≤ x) : 0 ≤ D.feedback x := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [(Lp.coeFn_nonneg _).mpr h,D.feedback_ae x] with ξ hp he
  rw [he,Pi.zero_apply]
  exact mul_nonneg (mul_nonneg D.threshold_pos.le (D.pos ξ))
    (by simpa only [slope_zero] using slope_mono (show 0 ≤ x ξ from hp))

theorem positive_loop (h : Forward univ Y (inside D.hg ∘ R))
    (e : Reverse univ (R-L) (D.feedback ∘ Y)) (hL : ∀ r, 0 ≤ L r)
    (hy : ∀ t, ∃ C, ∀ s ≤ t, ‖Y s‖ ≤ C) (hr : ∃ C, ∀ r, ‖R r-L r‖ ≤ C) :
    (∀ r, 0 ≤ Y r) ∧ (∀ r, L r ≤ R r) := by
  obtain ⟨C,hC⟩ := hr
  have hp : ∀ r, 0 ≤ Y r := by
    intro z
    refine slide (D := D) (Y := Y) (S := univ) ?_ z (mem_univ _)
    intro c _ hc r _
    obtain ⟨K,hK⟩ := hy r
    apply h.floor D.hg (subset_univ _) hK D.Y_inside
    intro s _
    rw [← map_smul]
    apply D.inside_mono
    exact (e.floor D.hg (subset_univ _) (fun t _ => hC t) D.P_graph (-c)
      (fun t _ => hc t (mem_univ t))).trans (sub_le_self _ (hL s))
  exact ⟨hp,fun r => sub_nonneg.mp (e.future D.hg (subset_univ _)
    (fun t _ => hC t) (fun t _ => feedback_nonneg (hp t)))⟩

theorem past_bound (h : D.reference.Motion univ X) (hb : ∃ C, ∀ r ≤ 0, ‖X r‖ ≤ C)
    (t : ℝ) : ∃ C, ∀ r ≤ t, ‖firstPart X r‖ ≤ C := by
  obtain ⟨C,hc⟩ := hb
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.cont.mono (subset_univ (Icc 0 t)))
  refine ⟨max C B,fun r hr => (norm_fst_le _).trans ?_⟩
  rcases le_total r 0 with hl|hl
  · exact (hc r hl).trans (le_max_left _ _)
  exact (hB r ⟨hl,hr⟩).trans (le_max_right _ _)

theorem nonnegative_entire (h : D.reference.Motion univ X)
    (hb : ∃ C, ∀ r ≤ 0, ‖X r‖ ≤ C) (hl : Reverse univ L 0)
    (hp : ∀ r, 0 ≤ L r) (hr : ∃ C, ∀ r, ‖(X r).2-L r‖ ≤ C) :
    (∀ r, 0 ≤ (X r).1) ∧ (∀ r, L r ≤ (X r).2) := by
  have he := (reference_adjoint h).sub hl
  rw [sub_zero] at he
  exact positive_loop (Y := firstPart X) (R := lastPart X) (reference_state h) he hp (past_bound h hb) hr

end Datum
end HeatSelection.Switch
