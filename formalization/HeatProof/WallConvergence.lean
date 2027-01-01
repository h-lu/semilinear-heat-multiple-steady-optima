module

public import HeatProof.WallDifferentiation

/-!
# Geometric majorants for the wall series and its derivatives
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

structure Scale (ε D : ℝ) : Prop where
  pos : 0 < ε
  outer : 1 ≤ D
  small : 4*ε*D < 1

theorem Scale.series (h : Scale ε D) (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^k*amp ε n*D^n) := by
  have hε := h.pos
  have hD := zero_lt_one.trans_le h.outer
  have hh : ‖4*ε*D‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact h.small
  refine ((summable_pow_mul_geometric_of_norm_lt_one k hh).mul_left ε).congr ?_
  intro n
  rw [amp,mul_pow (4*ε)]
  ring

theorem HeatJets.amp_bound (h : HeatJets ε U) (n : ℕ) (t : ℝ) :
    |U n t| ≤ amp ε n := by
  simpa using (h.bound n).bound 0 t

theorem HeatJets.rates (h : HeatJets ε U) (n : ℕ) (t : ℝ) :
    |deriv (U n) t| ≤ amp ε n * rate ε n := by
  simpa using (h.bound n).bound 1 t

theorem HeatJets.main (h : HeatJets ε U) (hd : Scale ε D) : SeriesOn D U := by
  refine ⟨fun n => (h.bound n).smooth.continuous,_,hd.series 0,?_⟩
  intro n t
  have hD := zero_lt_one.trans_le hd.outer
  rw [pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (h.amp_bound n t) (by positivity)

theorem HeatJets.time (h : HeatJets ε U) (hd : Scale ε D) : SeriesOn D (timeCoeff U) := by
  refine ⟨fun n => (h.bound n).diff.smooth.continuous,_,
    ((hd.series 1).add (hd.series 0)).mul_left (2*ε^2),?_⟩
  intro n t
  have hD := zero_lt_one.trans_le hd.outer
  refine (mul_le_mul_of_nonneg_right (h.rates n t) (pow_nonneg hD.le n)).trans ?_
  simp only [rate]
  exact le_of_eq (by ring)

theorem HeatJets.first_space (h : HeatJets ε U) (hd : Scale ε D) :
    SeriesOn D (shiftCoeff U) := by
  refine ⟨fun n => continuous_const.mul (h.bound (n+1)).smooth.continuous,_,
    (summable_nat_add_iff 1).mpr (hd.series 1),?_⟩
  intro n t
  have hD := zero_lt_one.trans_le hd.outer
  rw [shiftCoeff,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
    Nat.cast_add,Nat.cast_one,pow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.amp_bound _ _) (by positivity))
    (pow_le_pow_right₀ hd.outer (by omega)) (by positivity)
    (mul_nonneg (by positivity) (amp_nonneg hd.pos _))

theorem HeatJets.second_space (h : HeatJets ε U) (hd : Scale ε D) :
    SeriesOn D (shiftCoeff (shiftCoeff U)) := by
  refine ⟨fun n => continuous_const.mul ((h.first_space hd).cont (n+1)),_,
    (summable_nat_add_iff 2).mpr (hd.series 2),?_⟩
  intro n t
  have hD := zero_lt_one.trans_le hd.outer
  simp only [shiftCoeff,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,abs_mul,
    abs_of_pos (by positivity : 0 < (n:ℝ)+1),
    abs_of_pos (by positivity : 0 < (n:ℝ)+1+1),show n+1+1=n+2 by omega]
  rw [← mul_assoc]
  refine mul_le_mul (mul_le_mul ?_ (h.amp_bound _ _) (abs_nonneg _) (sq_nonneg _))
    (pow_le_pow_right₀ hd.outer (by omega)) (by positivity)
    (mul_nonneg (sq_nonneg _) (amp_nonneg hd.pos _))
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

end HeatSelection.Cubic
