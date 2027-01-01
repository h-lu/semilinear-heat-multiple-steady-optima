module

public import HeatProof.LocalBoth

/-!
# Absorbing perturbations at the endpoints and throughout a finite window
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

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


theorem peak (h : ContinuousOn X (Icc a b)) (hab : a ≤ b) (δ s : ℝ) :
    ∃ M, 0 ≤ M ∧ (∀ r ∈ Icc a b, ‖X r‖ ≤ M*Real.exp (δ*|r-s|)) ∧
      ∃ t ∈ Icc a b, ‖X t‖ = M*Real.exp (δ*|t-s|) := by
  have hc : ContinuousOn (fun t => ‖X t‖/Real.exp (δ*|t-s|)) (Icc a b) :=
    h.norm.div (by fun_prop) (by intro t _; exact (Real.exp_pos _).ne')
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  exact ⟨_,div_nonneg (norm_nonneg (X t)) (Real.exp_pos (δ*|t-s|)).le,
    fun r hr => (div_le_iff₀ (Real.exp_pos _)).mp (hm hr),
    t,ht,(div_mul_cancel₀ _ (Real.exp_pos _).ne').symm⟩

theorem finite_absorb (hδ : 0 < δ) (hz : δ ≤ d.k)
    (h : Arc D.ref S X f) (hi : Icc a b ⊆ S) (hs : s ∈ Icc a b)
    (hK : 0 ≤ K) (hk : d.localCoeff δ*K ≤ 1/2) (hc : ‖coords D (X s)‖ ≤ R)
    (hl : ‖D.fast (X a)‖ ≤ K*‖X a‖+R*Real.exp (δ*|a-s|))
    (hr : ‖D.fast (X b)‖ ≤ K*‖X b‖+R*Real.exp (δ*|b-s|))
    (hf : ∀ r ∈ Icc a b, ‖f r‖ ≤ K*‖X r‖+R*Real.exp (δ*|r-s|))
    (r : ℝ) (hr' : r ∈ Icc a b) :
    ‖X r‖ ≤ 2*d.localCoeff δ*R*Real.exp (δ*|r-s|) := by
  have hab := hs.1.trans hs.2
  obtain ⟨M,hM,hm,t,ht,he⟩ := peak (h.cont.mono hi) hab δ s
  have hh (u : ℝ) (hu : u ∈ Icc a b) :
      K*‖X u‖+R*Real.exp (δ*|u-s|) ≤ (K*M+R)*Real.exp (δ*|u-s|) := by
    rw [add_mul,mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hm _ hu) hK) _
  have hj := d.interior hδ hz h hi hs (hc.trans (le_add_of_nonneg_left (mul_nonneg hK hM)))
    (hl.trans (hh a (left_mem_Icc.mpr hab))) (hr.trans (hh b (right_mem_Icc.mpr hab)))
    (fun u hu => (hf u hu).trans (hh u hu)) t ht
  rw [he] at hj
  have hn := le_of_mul_le_mul_right hj (Real.exp_pos _)
  exact (hm _ hr').trans (mul_le_mul_of_nonneg_right (by
    linarith only [hn,mul_le_mul_of_nonneg_right hk hM]) (Real.exp_pos _).le)

end Decay

end Spectral
end HeatSelection.Switch
