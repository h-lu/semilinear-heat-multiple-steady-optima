module

public import HeatProof.JointTuning

/-!
# First departure and the cost of leaving a steady state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


theorem first_level {s t r : ℝ} {f : ℝ → ℝ} (h : s ≤ t)
    (hf : ContinuousOn f (Icc s t)) (hs : f s ≤ r) (ht : r ≤ f t) :
    ∃ a ∈ Icc s t, f a = r ∧ ∀ z ∈ Icc s a, f z ≤ r := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h hf (show r ∈ _ from ⟨hs,ht⟩)
  let A := {x : Icc s t | f x = r}
  have ha : IsClosed A := isClosed_eq hf.domRestrict continuous_const
  obtain ⟨a,⟨⟨y,hy⟩,h',rfl⟩,hl⟩ :=
    (ha.isCompact.image continuous_subtype_val).exists_isLeast
      (show (Subtype.val '' A).Nonempty from ⟨x,⟨x,hx⟩,he,rfl⟩)
  refine ⟨y,hy,h',fun z hz => ?_⟩
  by_contra! hn
  obtain ⟨v,hv,hi⟩ := intermediate_value_Icc hz.1
    (hf.mono (Icc_subset_Icc le_rfl (hz.2.trans hy.2))) (show r ∈ _ from ⟨hs,hn.le⟩)
  have heq : z = v := (hz.2.trans (hl ⟨⟨v,hv.1,hv.2.trans (hz.2.trans hy.2)⟩,hi,rfl⟩)).antisymm hv.2
  exact hn.ne ((congrArg f heq).trans hi).symm

namespace Datum.Bounds.Valid
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b} (h : Valid m w)

theorem zero_input {x : H g} (hx : ‖x‖ ≤ ‖w.a‖/2) (u : U g) :
    ‖u‖^2 ≤ inputFactor m w*h.charge x u := by
  have he : ‖x‖^2 ≤ w.priceFactor*w.barrier x := by
    obtain ⟨z,hz,hb⟩ := w.nearest x
    rcases hz with rfl|rfl
    · have ht := norm_sub_le_norm_sub_add_norm_sub w.a x 0
      rw [sub_zero,sub_zero,norm_sub_rev w.a x] at ht
      exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖x‖ ≤ ‖x-w.a‖ by linarith only [ht,hx]) 2).trans hb
    simpa only [sub_zero] using hb
  have h₁ := add_norm_sq (u-h.fits.feedback x) (h.fits.feedback x)
  rw [sub_add_cancel] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h.feedback_diff x 0) 2
  rw [h.fits.feedback_zero,sub_zero,sub_zero,mul_pow] at h₂
  have h₃ : ‖u-h.fits.feedback x‖^2 ≤ h.charge x u :=
    le_add_of_nonneg_right (mul_nonneg m.coef_pos.le (w.barrier_nn _))
  have h₄ : w.barrier x ≤ h.charge x u/m.coef :=
    (le_div_iff₀' m.coef_pos).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have hi := mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left h₄ w.priceFactor_pos.le)) (sq_nonneg b.top)
  rw [← mul_assoc,← mul_div_assoc,← div_mul_eq_mul_div] at hi
  unfold inputFactor
  linarith only [h₁,h₂,h₃,hi]

end Datum.Bounds.Valid
end HeatSelection.Switch
