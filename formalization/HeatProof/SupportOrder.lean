module

public import HeatProof.SlopeAccuracy

/-!
# Comparison using differentiable upper supports on a time interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace UpperTouch
variable {f g : ℝ → ℝ} {s t T a b c k r v u : ℝ}


theorem sub (h : UpperTouch f T k) (hg : HasDerivAt g c T) :
    UpperTouch (fun s => f s-g s) T (k-c) := by
  obtain ⟨j,hd,he,hh⟩ := h
  exact ⟨j-g,hd.sub hg,congrArg (· - g T) he,hh.mono fun s hs => sub_le_sub_right hs _⟩

theorem falls (h : UpperTouch f T k) (hk : k < 0) (ha : T < a) :
    ∃ s ∈ Ioc T a, f s < f T := by
  obtain ⟨j,hd,he,hh⟩ := h
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE _)
  obtain ⟨s,hs,hf,hj⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ha)).and
    ((hh.filter_mono nhdsWithin_le_nhds).and (ht.eventually_lt_const hk))).exists
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hs.1),zero_mul,sub_neg,he] at hj
  exact ⟨s,hs,hf.trans_lt hj⟩

theorem rises (h : UpperTouch f T k) (hk : 0 < k) (ha : a < T) :
    ∃ s ∈ Ico a T, f s < f T := by
  obtain ⟨j,hd,he,hh⟩ := h
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE _)
  obtain ⟨s,hs,hf,hj⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT ha)).and
    ((hh.filter_mono nhdsWithin_le_nhds).and (ht.eventually_const_lt hk))).exists
  rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hs.2),zero_mul,sub_neg,he] at hj
  exact ⟨s,hs,hf.trans_lt hj⟩

theorem decreasing (ha : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hh : ∀ s ∈ Icc a b, ∃ k, UpperTouch f s k ∧ k < 0) : f b ≤ f a := by
  obtain ⟨T,hT,ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha) hc
  obtain ⟨k,hk,hs⟩ := hh T hT
  rcases hT.2.eq_or_lt with he|he
  · rw [← he]
    exact ht (left_mem_Icc.mpr ha)
  obtain ⟨s,hu,hv⟩ := hk.falls hs he
  exact (hv.not_ge (ht (show s ∈ Icc a b from ⟨hT.1.trans hu.1.le,hu.2⟩))).elim

theorem increasing (ha : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hh : ∀ s ∈ Icc a b, ∃ k, UpperTouch f s k ∧ 0 < k) : f a ≤ f b := by
  obtain ⟨T,hT,ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha) hc
  obtain ⟨k,hk,hs⟩ := hh T hT
  rcases hT.1.eq_or_lt with he|he
  · rw [he]
    exact ht (right_mem_Icc.mpr ha)
  obtain ⟨s,hu,hv⟩ := hk.rises hs he
  exact (hv.not_ge (ht (show s ∈ Icc a b from ⟨hu.1,hu.2.le.trans hT.2⟩))).elim

end UpperTouch
end HeatSelection
