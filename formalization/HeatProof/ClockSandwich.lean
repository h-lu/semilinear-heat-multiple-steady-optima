module

public import HeatProof.ClockOrder

/-!
# Comparisons at nearby times from estimates at an entrance or an exit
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


structure Overtakes (f f' j j' : ℝ → ℝ) (a b M : ℝ) : Prop where
  first : ∀ t, HasDerivAt f (f' t) t
  second : ∀ t, HasDerivAt j (j' t) t
  speed : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f s = j t → j' t < f' s
  bound : ∀ t ∈ Icc a b, |f' t| ≤ M

namespace Overtakes
variable (h : Overtakes f f' j j' a b M)
include h

theorem shift (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hu : s+u ∈ Icc a b) (hv : t+u ∈ Icc a b)
    (hh : j s < f (s+u)) : j t < f (t+u) := by
  let d (r : ℝ) := f (r+u)-j r
  have hd (r) : HasDerivAt d (f' (r+u)-j' r) r :=
    ((h.first _).comp_add_const r u).sub (h.second r)
  apply sub_pos.mp (no_reversal (f := d)
    (continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt) hst ?_ (sub_pos.mpr hh))
  intro r hr he
  have hm : r+u ∈ Icc a b :=
    ⟨hu.1.trans (add_le_add_left hr.1 _),(add_le_add_left hr.2 _).trans hv.2⟩
  exact ⟨_,sub_pos.mpr (h.speed _ hm _ (Icc_subset_Icc hs.1 ht.2 hr) (sub_eq_zero.mp he)),hd _⟩

theorem move (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |f s-f t| ≤ M*|s-t| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (h.first r).hasDerivWithinAt) h.bound (convex_Icc _ _) ht hs

theorem lower (ht : a ≤ t) (ht' : t+u ≤ b) (hu : 0 ≤ u)
    (h₀ : |f a-j a| < c*u) (hc : ∀ r ∈ Icc a (a+u), c ≤ f' r) :
    j t-f t ≤ M*u := by
  have hs := ht.trans ((le_add_of_nonneg_right hu).trans ht')
  have hm : t ∈ Icc a b := ⟨ht,(le_add_of_nonneg_right hu).trans ht'⟩
  have hn : t+u ∈ Icc a b := ⟨ht.trans (le_add_of_nonneg_right hu),ht'⟩
  have hh : j a < f (a+u) := by
    have he := advance (le_add_of_nonneg_right hu) (fun _ _ => h.first _) hc
    linarith only [he,(abs_lt.mp h₀).1]
  have hl := h.shift (left_mem_Icc.mpr hs) hm ht
    ⟨le_add_of_nonneg_right hu,(add_le_add_left ht _).trans ht'⟩ hn hh
  have he := h.move hn hm
  rw [add_sub_cancel_left,abs_of_nonneg hu] at he
  linarith only [hl,(abs_le.mp he).2]

theorem upper (ht : a ≤ t-u) (ht' : t ≤ b) (hu : 0 ≤ u)
    (h₀ : |f b-j b| < c*u) (hc : ∀ r ∈ Icc (b-u) b, c ≤ f' r) :
    f t-j t ≤ M*u := by
  have hm : t ∈ Icc a b := ⟨ht.trans (sub_le_self _ hu),ht'⟩
  have hn : t-u ∈ Icc a b := ⟨ht,(sub_le_self _ hu).trans ht'⟩
  have hh : f (b-u) < j b := by
    have he := advance (sub_le_self _ hu) (fun _ _ => h.first _) hc
    linarith only [he,(abs_lt.mp h₀).2]
  have hl : f (t-u) ≤ j t := by
    by_contra! he
    exact hh.not_ge (h.shift (u := -u) hm (right_mem_Icc.mpr (hm.1.trans ht')) ht' hn
      ⟨ht.trans (sub_le_sub_right ht' u),sub_le_self _ hu⟩ he).le
  have he := h.move hm hn
  rw [sub_sub_cancel,abs_of_nonneg hu] at he
  linarith only [hl,(abs_le.mp he).2]

end Overtakes
end Datum.Bounds.Patch
end HeatSelection.Switch
