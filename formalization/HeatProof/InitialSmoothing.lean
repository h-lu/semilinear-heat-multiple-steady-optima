module

public import HeatProof.PairedMotion

/-!
# Smoothing a difference from the initial cut when the initial states agree
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral
variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}


theorem Arc.initial_smoothing (h : Arc 0 (Icc 0 (t+1)) X f) (hg : Allowed g)
    (h₀ : (X 0).1 = 0) {R M : ℝ} (hr : 0 ≤ R) (hm : 0 ≤ M)
    (hx : ∀ r ∈ Icc 0 (t+1), ‖X r‖ ≤ R)
    (hf : ∀ r ∈ Icc 0 (t+1), ‖f r‖ ≤ M) (hs : s ∈ Icc 0 t) :
    PairBound (X s) (smoothSize g R M) := by
  have hu : ∀ r ∈ Icc 0 (t+1), ‖total 0 X f r‖ ≤ M := by
    simpa only [total,zero_apply,zero_add] using hf
  have hi : s+1 ≤ t+1 := add_le_add_left hs.2 _
  have hj : s ≤ s+1 := le_add_of_nonneg_right zero_le_one
  by_cases he : 1 ≤ s
  · have ha := Icc_subset_Icc (sub_nonneg.mpr he) hi
    exact h.spatial hg ha hm (fun r he => hx _ (ha he)) (fun r he => hu _ (ha he))
  have hn := nashFactor_pos g
  constructor
  · rcases hs.1.eq_or_lt with rfl|hp
    · rw [h₀]
      filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ he
      rw [he,Pi.zero_apply,abs_zero,smoothSize]
      positivity
    have hy := h.forward hg (Icc_subset_Icc_right (hj.trans hi)) hp.le
    rw [sub_zero] at hy
    have hl := (lt_of_not_ge he).le
    have hw := hy.lag_bound hg hp hl (M := M) (by
      filter_upwards [dt_ae_closed 0 s] with r hr
      change ‖(total 0 X f (0+r)).1‖ ≤ M
      rw [zero_add]
      exact (max_le_iff.mp (hu _ (Icc_subset_Icc_right (hj.trans hi) hr))).1) hm
    simp only [offset,firstPart,zero_add,h₀,norm_zero,zero_div] at hw
    apply hw.mono
    rw [smoothSize,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity)
      (fourth_le_one hl)).trans (le_add_of_nonneg_left hr)) hn.le
  have hy := h.backward hg (Icc_subset_Icc hs.1 hi) hj
  rw [add_sub_cancel_left] at hy
  have hw := hy.lag_bound hg one_pos le_rfl (M := M) (by
    filter_upwards [dt_ae_closed 0 1] with r hr
    rw [Pi.neg_apply,norm_neg]
    exact (max_le_iff.mp (hu (s+1-r) ⟨by linarith only [hr.2,hs.1],
      (sub_le_self _ hr.1).trans hi⟩)).2) hm
  simp only [backwards,lastPart,add_sub_cancel_right,fourth_one,mul_one,div_one] at hw
  exact hw.mono (mul_le_mul_of_nonneg_left (add_le_add_left
    (max_le_iff.mp (hx _ ⟨hs.1.trans hj,hi⟩)).2 _) hn.le)

end Spectral
end HeatSelection.Switch
