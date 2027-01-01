module

public import HeatProof.FastComparison

/-!
# One-sided comparison of a scalar coordinate at a shared level
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
variable {a b s t r u v k c e A B C L M R : ℝ} {f f' j j' : ℝ → ℝ}


theorem no_reversal (hf : Continuous f) (hst : s ≤ t)
    (hd : ∀ r ∈ Icc s t, f r = 0 → ∃ a : ℝ, 0 < a ∧ HasDerivAt f a r)
    (hs : 0 < f s) : 0 < f t := by
  by_contra! ht
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hst hf.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨ht,hs.le⟩)
  obtain ⟨r,⟨hr,he⟩,hm⟩ := (isCompact_Icc.inter_right
    (isClosed_eq hf (continuous_const (y := (0:ℝ))))).exists_isMinOn
      (show (Icc s t ∩ {x | f x = 0}).Nonempty from ⟨x,hx,hz⟩) continuousOn_id
  change f r = 0 at he
  have hl : s < r := hr.1.lt_of_ne fun h => hs.ne' (h.symm ▸ he)
  have hi : IsMaxOn (-f) (Icc s r) r := by
    intro y hy
    change -f y ≤ -f r
    rw [he,neg_le_neg_iff]
    by_contra! hn
    obtain ⟨z,hz,h₀⟩ := intermediate_value_Icc' hy.1 hf.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,hs.le⟩)
    have hj : r ≤ z := hm ⟨Icc_subset_Icc_right (hy.2.trans hr.2) hz,h₀⟩
    exact hn.ne ((hz.2.antisymm (hy.2.trans hj)) ▸ h₀)
  obtain ⟨a,ha,hf⟩ := hd r hr he
  exact (neg_neg_of_pos ha).not_ge (Leg.max_derivative (right_mem_Icc.mpr hl.le) hl hi hf.neg)

theorem advance (hs : s ≤ t) (hd : ∀ r ∈ Icc s t, HasDerivAt f (f' r) r)
    (hc : ∀ r ∈ Icc s t, c ≤ f' r) : c*(t-s) ≤ f t-f s := by
  rcases hs.eq_or_lt with rfl|hl
  · simp
  have he : ContinuousOn f (Icc s t) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hh⟩ := exists_hasDerivAt_eq_slope f f' hl he
    (fun _ h' => hd _ (Ioo_subset_Icc_self h'))
  have hv := hc r (Ioo_subset_Icc_self hr)
  rwa [hh,le_div_iff₀ (sub_pos.mpr hl)] at hv

end Datum.Bounds.Patch
end HeatSelection.Switch
