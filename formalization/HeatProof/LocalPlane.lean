module

public import HeatProof.ReducedEquation

/-!
# Integral estimates for the projected equation on an arbitrary segment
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


variable {δ M K : ℝ}

theorem Arc.local_plane (h : Arc D.ref S X f) (hi : uIcc 0 t ⊆ S)
    (hδ : 0 < δ) (hc : ‖coords D (X 0)‖ ≤ M)
    (hf : ∀ r ∈ uIcc 0 t, ‖f r‖ ≤ M*Real.exp (δ*|r|)) :
    ‖D.center (X t)‖ ≤ Decay.planeFactor D δ*M*Real.exp (δ*|t|) := by
  have hm := (norm_nonneg _).trans hc
  obtain ⟨hp,hv⟩ := (coordinates_le _ _).mp hc
  have hh (r : ℝ) (hr : r ∈ uIcc 0 t) :
      ‖D.velCoord (X r)‖ ≤ Decay.velFactor D δ*M*Real.exp (δ*|r|) :=
    Decay.local_increments (u := fun r => D.velCoord (X r)) (f := f) (F := D.velCoord)
      hδ hm hv ((h.vel hi).sub_eq_integral hr left_mem_uIcc)
      (fun i hh => hf i (uIcc_subset_uIcc_left hr hh))
  have hl := (h.pos hi).sub_eq_integral right_mem_uIcc left_mem_uIcc
  let J := Decay.velFactor D δ+‖D.posCoord‖
  have hk : 0 ≤ J := by unfold J Decay.velFactor; positivity
  have he := both_increments (x := fun r => D.velCoord (X r)+D.posCoord (f r))
    (t := t) hδ (mul_nonneg hk hm) (by
      intro r hr
      unfold J
      rw [add_mul,add_mul,mul_assoc ‖D.posCoord‖]
      exact (norm_add_le _ _).trans (add_le_add (hh _ hr)
        ((D.posCoord.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf _ hr) (norm_nonneg _)))))
  have hq : ‖D.posCoord (X t)‖ ≤ Decay.posFactor D δ*M*Real.exp (δ*|t|) := by
    rw [sub_eq_iff_eq_add'.mp hl,Decay.posFactor,add_mul,one_mul,add_mul,div_mul_eq_mul_div]
    exact (norm_add_le _ _).trans (add_le_add (hp.trans (le_mul_of_one_le_right hm
      (Real.one_le_exp_iff.mpr (mul_nonneg hδ.le (abs_nonneg _))))) he)
  rw [D.center_eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Decay.planeFactor,add_mul,add_mul,mul_comm _ ‖D.axisPair‖,
    mul_comm _ ‖D.conjugate‖,mul_assoc ‖D.axisPair‖,mul_assoc ‖D.conjugate‖,
    mul_assoc ‖D.axisPair‖,mul_assoc ‖D.conjugate‖]
  exact add_le_add (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hh _ right_mem_uIcc) (norm_nonneg _))

theorem Arc.plane_from (h : Arc D.ref S X f) (hi : Icc a b ⊆ S)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hδ : 0 < δ) (hc : ‖coords D (X s)‖ ≤ M)
    (hf : ∀ r ∈ Icc a b, ‖f r‖ ≤ M*Real.exp (δ*|r-s|)) :
    ‖D.center (X t)‖ ≤ Decay.planeFactor D δ*M*Real.exp (δ*|t-s|) := by
  have he : MapsTo (fun r => s+r) (uIcc 0 (t-s)) (Icc a b) := by
    intro r hr
    rcases le_total 0 (t-s) with h₁|h₁
    · rw [uIcc_of_le h₁] at hr
      exact ⟨by linarith only [hr.1,hs.1],by linarith only [hr.2,ht.2]⟩
    rw [uIcc_of_ge h₁] at hr
    exact ⟨by linarith only [hr.1,ht.1],by linarith only [hr.2,hs.2]⟩
  have hh := (h.shift s).local_plane (t := t-s) (fun _ hr => hi (he hr)) hδ
    (by simpa only [add_zero] using hc) (by
      intro r hr
      simpa only [add_sub_cancel_left] using hf (s+r) (he hr))
  rwa [add_sub_cancel] at hh

end Spectral
end HeatSelection.Switch
