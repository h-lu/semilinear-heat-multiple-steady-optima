module

public import HeatProof.ClockSandwich

/-!
# Recovering a full phase estimate inside a time window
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


namespace Overtakes
variable (h : Overtakes f f' j j' a b M)
include h

theorem window (ht : a ≤ t-u) (ht' : t+1+u ≤ b) (hu : 0 ≤ u)
    (ha : |f a-j a| < c*u) (hb : |f b-j b| < c*u)
    (hc : ∀ s ∈ Icc a (a+u), c ≤ f' s) (hd : ∀ s ∈ Icc (b-u) b, c ≤ f' s) :
    ∃ s ∈ Icc t (t+1), |f s-j s|+|f' s-j' s| ≤ 3*M*u := by
  have hh (s) (hs : s ∈ Icc t (t+1)) : |f s-j s| ≤ M*u := by
    refine abs_le.mpr ⟨neg_le.mp ?_,h.upper (ht.trans (sub_le_sub_right hs.1 u))
      (by linarith only [hs.2,ht',hu]) hu hb hd⟩
    rw [neg_sub]
    exact h.lower (by linarith only [ht,hs.1,hu])
      ((add_le_add_left hs.2 u).trans ht') hu ha hc
  have hi : t < t+1 := by linarith
  have hj (s) := (h.first s).sub (h.second s)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ hi
    (continuous_iff_continuousAt.mpr fun s => (hj s).continuousAt).continuousOn (fun s _ => hj s)
  change f' s-j' s = (f (t+1)-j (t+1)-(f t-j t))/(t+1-t) at he
  rw [add_sub_cancel_left,div_one] at he
  refine ⟨s,Ioo_subset_Icc_self hs,?_⟩
  rw [he]
  linarith only [hh s (Ioo_subset_Icc_self hs),hh t (left_mem_Icc.mpr hi.le),
    hh _ (right_mem_Icc.mpr hi.le),abs_sub (f (t+1)-j (t+1)) (f t-j t)]

end Overtakes
end Datum.Bounds.Patch
end HeatSelection.Switch
