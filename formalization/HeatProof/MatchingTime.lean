module

public import HeatProof.EntryAngle

/-!
# Local inversion with an absolute bound on the speed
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}


theorem displacement {f f' : ℝ → ℝ} {c : ℝ}
    (hs : s ≤ t) (hd : ∀ r ∈ Icc s t, HasDerivAt f (f' r) r) (hc : ∀ r ∈ Icc s t, c ≤ |f' r|) :
    c*(t-s) ≤ |f t-f s| := by
  by_cases h : s < t
  · have he : ContinuousOn f (Icc s t) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
    obtain ⟨r,hr,hh⟩ := exists_hasDerivAt_eq_slope f f' h he
      (fun _ h' => hd _ (Ioo_subset_Icc_self h'))
    have hl := hc _ (Ioo_subset_Icc_self hr)
    rwa [hh,abs_div,abs_of_pos (sub_pos.mpr h),le_div_iff₀ (sub_pos.mpr h)] at hl
  rw [hs.eq_or_lt.resolve_right h,sub_self,mul_zero]
  exact abs_nonneg _

theorem displacement_abs {f f' : ℝ → ℝ} {c : ℝ}
    (hd : ∀ r ∈ uIcc s t, HasDerivAt f (f' r) r) (hc : ∀ r ∈ uIcc s t, c ≤ |f' r|) :
    c*|t-s| ≤ |f t-f s| := by
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at hd hc
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact displacement h hd hc
  rw [uIcc_of_ge h] at hd hc
  rw [abs_sub_comm t s,abs_sub_comm (f t),abs_of_nonneg (sub_nonneg.mpr h)]
  exact displacement h hd hc

theorem match_time {f f' : ℝ → ℝ} {c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hd : ∀ t ∈ Icc (-r) r, HasDerivAt f (f' t) t)
    (hl : ∀ t ∈ Icc (-r) r, c ≤ |f' t|) (hy : |f 0-q| ≤ c*r/4) :
    ∃ t ∈ Icc (-r) r, f t = q ∧ c*|t| ≤ |f 0-q| := by
  have h₀ : 0 ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  have hk : ContinuousOn f (Icc (-r) r) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (show (Icc (-r) r).Nonempty from ⟨0,h₀⟩)
    ((hk.sub (continuousOn_const (c := q))).pow 2)
  have hb : (f t-q)^2 ≤ (f 0-q)^2 := hm h₀
  have hh : |f t-q| ≤ |f 0-q| := le_of_sq_le_sq (by rwa [sq_abs,sq_abs]) (abs_nonneg _)
  have hi := uIcc_subset_Icc h₀ ht
  have he := displacement_abs (f := f) (f' := f') (fun _ h => hd _ (hi h))
    (fun _ h => hl _ (hi h))
  rw [sub_zero] at he
  have hj : |t| < r := by
    have hf := abs_add_le (f t-q) (q-f 0)
    rw [sub_add_sub_cancel,abs_sub_comm q] at hf
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [he,hf,hy,hh,mul_pos hc hr]
  have hm' : IsMinOn (fun x => (f x-q)^2) (Icc (-r) r) t := hm
  have ht' := (hm'.isLocalMin (Icc_mem_nhds (abs_lt.mp hj).1
    (abs_lt.mp hj).2)).hasDerivAt_eq_zero (((hd t ht).sub_const q).pow 2)
  have hv : f' t ≠ 0 := abs_pos.mp (hc.trans_le (hl t ht))
  have heq : f t = q := by
    simp [hv,sub_eq_zero] at ht'
    exact ht'
  rw [heq,abs_sub_comm] at he
  exact ⟨t,ht,heq,he⟩

end Datum.Bounds.Patch
end HeatSelection.Switch
