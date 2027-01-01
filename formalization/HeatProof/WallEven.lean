module

public import HeatProof.WallSignal

/-!
# Vanishing even powers through the measurement remainder
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}

theorem HeatJets.even (h : HeatJets ε U) (n : ℕ) (hn : Even n) :
    U n = fun _ => 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact h.zero
    | 1 => exact False.elim (by simp at hn)
    | n+2 =>
      have hm : Even n := by
        rw [Nat.even_iff] at hn ⊢
        omega
      ext t
      apply mul_left_cancel₀ (divisor_pos n).ne'
      rw [h.step,ih n (by omega) hm,deriv_const',zero_add,mul_zero]
      unfold tripleCoeff convolve
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      by_cases hk : Even (n-i)
      · rw [ih _ (by omega) hk,mul_zero]
      rw [show (∑ j ∈ Finset.range (i+1), U j t*U (i-j) t) = 0 from ?_,zero_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      by_cases hj : Even j
      · rw [ih _ (by omega) hj,zero_mul]
      have hl : Even (i-j) := by
        rw [Nat.even_iff] at hm hk hj ⊢
        omega
      rw [ih _ (by omega) hl,mul_zero]

theorem HeatJets.initial (h : HeatJets ε U) (t : ℝ) :
    deriv (U 1) t = 6*U 3 t := by
  have h₁ := h.step 1 t
  norm_num [divisor,tripleCoeff,convolve,Finset.sum_range_succ,h.zero] at h₁
  linarith only [h₁]

theorem HeatJets.third (h : HeatJets ε U) (t : ℝ) :
    deriv (U 3) t = 20*U 5 t-U 1 t^3 := by
  have h₁ := h.step 3 t
  norm_num [divisor,tripleCoeff,convolve,Finset.sum_range_succ,h.zero,
    h.even 2 (by decide)] at h₁
  linarith only [h₁]

theorem HeatJets.fifth (h : HeatJets ε U) (t : ℝ) :
    deriv (U 5) t = 42*U 7 t-3*U 1 t^2*U 3 t := by
  have h₁ := h.step 5 t
  norm_num [divisor,tripleCoeff,convolve,Finset.sum_range_succ,h.zero,
    h.even 2 (by decide),h.even 4 (by decide)] at h₁
  linarith only [h₁]

theorem HeatJets.ninth (h : HeatJets ε U) (t : ℝ) :
    deriv (U 9) t = 110*U 11 t-
      (3*U 1 t^2*U 7 t+6*U 1 t*U 3 t*U 5 t+U 3 t^3) := by
  have h₁ := h.step 9 t
  norm_num [divisor,tripleCoeff,convolve,Finset.sum_range_succ,h.zero,
    h.even 2 (by decide),h.even 4 (by decide),h.even 6 (by decide),h.even 8 (by decide)] at h₁
  linarith only [h₁]

end HeatSelection.Cubic
