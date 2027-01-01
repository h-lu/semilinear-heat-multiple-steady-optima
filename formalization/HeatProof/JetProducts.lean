module

public import HeatProof.JetBound

/-!
# Leibniz bounds and finite cubic Cauchy products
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

theorem JetBound.mul (hf : JetBound T A L f) (hg : JetBound T B K h) :
    JetBound T (A*B) (L+K) (fun t => f t*h t) := by
  refine ⟨hf.smooth.mul hg.smooth,fun t => by rw [hf.periodic t,hg.periodic t],fun n t => ?_⟩
  rw [iteratedDeriv_fun_mul ((hf.smooth_n n).contDiffAt)
    ((hg.smooth_n n).contDiffAt),add_pow,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (n.choose i))]
  have h₁ := mul_le_mul_of_nonneg_left (hf.bound i t) (Nat.cast_nonneg (n.choose i))
  exact (mul_le_mul h₁ (hg.bound (n-i) t) (abs_nonneg _)
    ((mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)).trans h₁)).trans_eq (by ring)

theorem JetBound.sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, JetBound T A L (f i)) :
    JetBound T ((s.card:ℝ)*A) L (fun t => ∑ i ∈ s, f i t) := by
  refine ⟨ContDiff.sum (fun i hi => (h i hi).smooth),
    fun t => Finset.sum_congr rfl (fun i hi => (h i hi).periodic t),fun n t => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => ((h i hi).smooth_n n).contDiffAt),mul_assoc,
    ← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _
    (fun i hi => (h i hi).bound _ _))

def convolve (U V : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range (n+1), U i t*V (n-i) t

def tripleCoeff (U : ℕ → ℝ → ℝ) := convolve (convolve U U) U

theorem tripleCoeff_congr (hu : ∀ i ≤ n, U i = V i) : tripleCoeff U n = tripleCoeff V n := by
  ext t
  unfold tripleCoeff convolve
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hu (n-i) (Nat.sub_le _ _)]
  congr 1
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact Finset.sum_congr rfl fun j hj => by
    rw [hu j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi'),
      hu (i-j) ((Nat.sub_le _ _).trans hi')]

end HeatSelection.Cubic
