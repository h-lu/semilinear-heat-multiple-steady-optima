module

public import HeatProof.JetProducts

/-!
# Exponential majorant for wall coefficients with all time derivatives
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

def amp (ε : ℝ) (n : ℕ) := ε*(4*ε)^n
def rate (ε : ℝ) (n : ℕ) := ((n:ℝ)+1)*2*ε^2

theorem amp_nonneg (hε : 0 < ε) (n : ℕ) : 0 ≤ amp ε n := by unfold amp;positivity
theorem rate_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ rate ε n := by unfold rate;positivity

theorem JetBound.change {B D : ℝ} (h : JetBound T A K f)
    (ha : A = B) (hk : K = D) : JetBound T B D f := ha ▸ hk ▸ h

theorem pair_coeff (h : ∀ i ≤ n, JetBound T (amp ε i) (rate ε i) (U i)) :
    JetBound T (((n:ℝ)+1)*(ε*amp ε n)) (rate ε (n+1)) (convolve U U n) := by
  have hk (i) (hi : i ∈ Finset.range (n+1)) :
      JetBound T (ε*amp ε n) (rate ε (n+1)) (fun t => U i t*U (n-i) t) := by
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine ((h i hi').mul (h (n-i) (Nat.sub_le _ _))).change ?_ ?_
    · unfold amp
      rw [← Nat.add_sub_of_le hi',pow_add,Nat.add_sub_of_le hi']
      ring
    unfold rate
    rw [Nat.cast_sub hi']
    push_cast
    ring
  have hs := JetBound.sum (f := fun i t => U i t*U (n-i) t) hk
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at hs
  exact hs

theorem triple_coeff (hε : 0 < ε)
    (h : ∀ i ≤ n, JetBound T (amp ε i) (rate ε i) (U i)) :
    JetBound T (((n:ℝ)+1)^2*(ε^2*amp ε n)) (rate ε (n+2)) (tripleCoeff U n) := by
  have hk (i) (hi : i ∈ Finset.range (n+1)) :
      JetBound T (((n:ℝ)+1)*(ε^2*amp ε n)) (rate ε (n+2))
        (fun t => convolve U U i t*U (n-i) t) := by
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h₁ := pair_coeff (fun j hj => h j (hj.trans hi'))
    have h₂ : JetBound T (((n:ℝ)+1)*(ε*amp ε i)) (rate ε (i+1)) (convolve U U i) := by
      have := amp_nonneg hε i
      exact h₁.mono (by gcongr) le_rfl (by positivity) (rate_nonneg _ _)
    refine (h₂.mul (h (n-i) (Nat.sub_le _ _))).change ?_ ?_
    · unfold amp
      rw [← Nat.add_sub_of_le hi',pow_add,Nat.add_sub_of_le hi']
      ring
    unfold rate
    rw [Nat.cast_sub hi']
    push_cast
    ring
  have hs := JetBound.sum (f := fun i t => convolve U U i t*U (n-i) t) hk
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one,← mul_assoc,← sq] at hs
  exact hs

end HeatSelection.Cubic
