module

public import HeatProof.CubicLoop

/-!
# Uniform thirteenth-order remainders on both sides of the periodic example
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
variable {κ : Kernels} {β : ℝ} {X Y : H (segment r R)}
    {Y₀ V₀ L₀ D₀ F₀ : ℝ → ℝ → ℝ}
variable {Y' : ℝ → ℝ → ℝ} {y' : Path (segment r R)} {u' : Input (segment r R)}

theorem SeriesOn.tail (h : SeriesOn D U) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s, s ∈ Icc 0 1 →
      |series U t s - ∑ i ∈ Finset.range 13, U i t*s^i| ≤ C*s^13 := by
  obtain ⟨W,hW,hb⟩ := h.major
  have hv := (summable_nat_add_iff 13).mpr hW
  refine ⟨∑' n : ℕ, W (n+13),tsum_nonneg (fun n =>
    (mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans hd) _)).trans (hb (n+13) 0)),?_⟩
  intro t s hs
  have h₁ := h.summable t (s := s) (by rw [abs_of_nonneg hs.1];exact hs.2.trans hd)
  have h₂ := (summable_nat_add_iff 13).mpr h₁
  rw [series,← h₁.sum_add_tsum_nat_add 13,add_sub_cancel_left,← Real.norm_eq_abs,← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm h₂.norm).trans
    (h₂.norm.tsum_le_tsum (fun n => ?_) (hv.mul_right _))
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hs.1,pow_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs.1 _)
  refine le_trans ?_ (hb _ t)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_one₀ hs.1 hs.2).trans (one_le_pow₀ hd)) (abs_nonneg _)

theorem HeatJets.poly (h : HeatJets ε U) (t s : ℝ) :
    (∑ i ∈ Finset.range 13, U i t*s^i) =
      oddPolynomial (U 1 t) (U 3 t) (U 5 t) (U 7 t) (U 9 t) (U 11 t) s := by
  norm_num [oddPolynomial,Finset.sum_range_succ,h.zero,h.even 2 (by decide),
    h.even 4 (by decide),h.even 6 (by decide),h.even 8 (by decide),
    h.even 10 (by decide),h.even 12 (by decide)]

theorem PeriodicExample.tail (h : PeriodicExample R r ε U Y' y' u') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Side) (t : ℝ), ∀ s ∈ Icc 0 (min 1 (R-r)),
      |face i R (Y' t) s -
        oddPolynomial (U 1 t) (U 3 t) (U 5 t) (U 7 t) (U 9 t) (U 11 t) s| ≤ C*s^13 := by
  obtain ⟨C,hC,h₁⟩ := (h.jets.main h.scale).tail h.scale.outer
  refine ⟨C,hC,fun i t s hs => ?_⟩
  rw [h.sides _ _ _ ⟨hs.1,(le_min_iff.mp hs.2).2⟩,← h.jets.poly]
  exact h₁ t s ⟨hs.1,(le_min_iff.mp hs.2).1⟩

end HeatSelection.Cubic
