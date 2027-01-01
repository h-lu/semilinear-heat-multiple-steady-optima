module

public import HeatProof.SignalMean
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Power series with time-dependent coefficients and uniform absolute convergence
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

def series (U : ℕ → ℝ → ℝ) (t s : ℝ) := ∑' n, U n t*s^n

def shiftCoeff (U : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) := ((n:ℝ)+1)*U (n+1) t

def timeCoeff (U : ℕ → ℝ → ℝ) (n : ℕ) := deriv (U n)

structure SeriesOn (D : ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ n, Continuous (U n)
  major : ∃ W : ℕ → ℝ, Summable W ∧ ∀ n t, |U n t| *D^n ≤ W n

theorem term_abs (U : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) (hs : |s| ≤ D) :
    ‖U n t*s^n‖ ≤ |U n t| *D^n := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs _) (abs_nonneg _)

theorem SeriesOn.summable (h : SeriesOn D U) (t : ℝ) (hs : |s| ≤ D) :
    Summable (fun n => U n t*s^n) := by
  obtain ⟨_,hh,hb⟩ := h.major
  exact hh.of_norm_bounded fun n => (term_abs _ _ _ hs).trans (hb n t)

theorem SeriesOn.continuous (h : SeriesOn D U) :
    ContinuousOn (fun p : ℝ × ℝ => series U p.1 p.2) {p | |p.2| ≤ D} := by
  obtain ⟨W,hh,hb⟩ := h.major
  exact continuousOn_tsum (f := fun n (p : ℝ × ℝ) => U n p.1*p.2^n)
    (fun n => (((h.cont n).comp continuous_fst).mul (continuous_snd.pow n)).continuousOn)
    hh (fun n p hp => (term_abs _ _ _ hp).trans (hb _ _))

theorem SeriesOn.at_zero (h : SeriesOn D U) (hD : 0 ≤ D) (t : ℝ) :
    series U t 0 = U 0 t := by
  rw [series,(h.summable t (s := 0) (by simpa using hD)).tsum_eq_zero_add]
  simp

theorem SeriesOn.time (h : SeriesOn D U) (hd : SeriesOn D (timeCoeff U))
    (hu : ∀ n, Differentiable ℝ (U n)) (hs : |s| ≤ D) (t : ℝ) :
    HasDerivAt (fun x => series U x s) (series (timeCoeff U) t s) t := by
  obtain ⟨W,hh,hb⟩ := hd.major
  exact hasDerivAt_tsum (g := fun n x => U n x*s^n) (g' := fun n x => timeCoeff U n x*s^n)
    hh (fun n x => ((hu n x).hasDerivAt.mul_const _))
    (fun n x => (term_abs _ _ _ hs).trans (hb _ _)) (h.summable t hs) _

end HeatSelection.Cubic
