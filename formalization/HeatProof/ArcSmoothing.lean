module

public import HeatProof.SheetSlope

/-!
# Spatial smoothing on an interior window of the coupled integral graph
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

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

variable {δ M K : ℝ} {u v p q : ℝ → ℝ}


def PairBound (x : E g) (R : ℝ) : Prop := BoundedBy x.1 R ∧ BoundedBy x.2 R

theorem PairBound.mono {x : E g} (h : PairBound x R) (hr : R ≤ M) :
    PairBound x M := ⟨h.1.mono hr,h.2.mono hr⟩

theorem Arc.spatial (h : Arc V S X f) (hg : Allowed g)
    (hs : Icc (t-1) (t+1) ⊆ S) (hM : 0 ≤ M)
    (hx : ∀ r ∈ Icc (t-1) (t+1), ‖X r‖ ≤ R)
    (hf : ∀ r ∈ Icc (t-1) (t+1), ‖total V X f r‖ ≤ M) :
    PairBound (X t) (smoothSize g R M) := by
  have hl : t-1 ≤ t := sub_le_self t zero_le_one
  have hr : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
  have h₁ := h.forward hg ((Icc_subset_Icc_right hr).trans hs) hl
  have h₂ := h.backward hg ((Icc_subset_Icc_left hl).trans hs) hr
  rw [sub_sub_cancel] at h₁
  rw [add_sub_cancel_left] at h₂
  constructor
  · have hh := h₁.lag_bound hg one_pos le_rfl (M := M) (by
      filter_upwards [dt_ae_closed 0 1] with r hr
      exact (max_le_iff.mp (hf (t-1+r) ⟨le_add_of_nonneg_right hr.1,
        by linarith only [hr.2]⟩)).1) hM
    simp only [offset,firstPart,sub_add_cancel,fourth_one,mul_one,div_one] at hh
    exact hh.mono (mul_le_mul_of_nonneg_left (add_le_add_left
      (max_le_iff.mp (hx _ (left_mem_Icc.mpr (hl.trans hr)))).1 _) (nashFactor_pos g).le)
  · have hh := h₂.lag_bound hg one_pos le_rfl (M := M) (by
      filter_upwards [dt_ae_closed 0 1] with r hr
      rw [Pi.neg_apply,norm_neg]
      exact (max_le_iff.mp (hf (t+1-r) ⟨by linarith only [hr.2],
        sub_le_self _ hr.1⟩)).2) hM
    simp only [backwards,lastPart,add_sub_cancel_right,fourth_one,mul_one,div_one] at hh
    exact hh.mono (mul_le_mul_of_nonneg_left (add_le_add_left
      (max_le_iff.mp (hx _ (right_mem_Icc.mpr (hl.trans hr)))).2 _) (nashFactor_pos g).le)

theorem Arc.window_sup (h : Arc V S X f) (hg : Allowed g)
    (hs : Icc (t-1) (t+1) ⊆ S) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hx : ∀ r ∈ Icc (t-1) (t+1), ‖X r‖ ≤ R)
    (hf : ∀ r ∈ Icc (t-1) (t+1), ‖f r‖ ≤ M) :
    PairBound (X t) (smoothSize g R (‖V‖*R+M)) := by
  apply h.spatial hg hs (by positivity) hx
  intro r hr
  exact (norm_add_le (V (X r)) (f r)).trans (add_le_add
    ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx r hr) (norm_nonneg _))) (hf _ hr))

end Spectral
end HeatSelection.Switch
