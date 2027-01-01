module

public import HeatProof.WallSeries

/-!
# Differentiation in the wall distance and multiplication of the convergent series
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

theorem SeriesOn.space (h : SeriesOn D U) (hd : SeriesOn D (shiftCoeff U))
    (hs : |s| < D) (t : ℝ) :
    HasDerivAt (series U t) (series (shiftCoeff U) t s) s := by
  obtain ⟨W,hW,hb⟩ := hd.major
  let V : ℕ → ℝ := fun n => if n = 0 then 0 else W (n-1)
  have hv : Summable V := (summable_nat_add_iff 1).mp (by simpa [V] using hW)
  let g (n : ℕ) (x : ℝ) := U n t*x^n
  let k (n : ℕ) (x : ℝ) := U n t*((n:ℝ)*x^(n-1))
  have hk (n : ℕ) (x : ℝ) : k (n+1) x = shiftCoeff U n t*x^n := by
    simp only [k,shiftCoeff,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring
  have h₁ (n : ℕ) (x : ℝ) (_ : x ∈ Ioo (-D) D) : HasDerivAt (g n) (k n x) x := by
    simpa only [g,k,mul_one,Pi.pow_apply] using (((hasDerivAt_id' x).pow n).const_mul (U n t))
  have h₂ (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-D) D) : ‖k n x‖ ≤ V n := by
    cases n with
    | zero => simp [k,V]
    | succ n =>
      rw [hk,show V (n+1) = W n by simp [V]]
      exact (term_abs _ _ _ (abs_lt.mpr hx).le).trans (hb n t)
  have hm : s ∈ Ioo (-D) D := abs_lt.mp hs
  have hi := hasDerivAt_tsum_of_isPreconnected hv isOpen_Ioo isPreconnected_Ioo
    h₁ h₂ hm (h.summable t hs.le) hm
  have hj := hv.of_norm_bounded (f := fun n => k n s) fun n => h₂ n s hm
  rw [hj.tsum_eq_zero_add,show k 0 s = 0 by simp [k],zero_add] at hi
  simp_rw [hk] at hi
  exact hi

theorem convolve_term (U V : ℕ → ℝ → ℝ) (t s : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (U i t*s^i)*(V (n-i) t*s^(n-i))) =
      convolve U V n t*s^n := by
  rw [convolve,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs : s^n = s^i*s^(n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [hs]
  ring

theorem SeriesOn.cube (h : SeriesOn D U) (hs : |s| ≤ D) (t : ℝ) :
    series U t s^3 = series (tripleCoeff U) t s := by
  have ha := (h.summable t hs).norm
  have hb := summable_norm_sum_mul_range_of_summable_norm ha ha
  have h₁ := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha ha
  simp_rw [convolve_term] at h₁ hb
  have h₂ := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hb ha
  simp_rw [convolve_term] at h₂
  rw [pow_succ,sq,series,h₁,h₂]
  rfl

end HeatSelection.Cubic
