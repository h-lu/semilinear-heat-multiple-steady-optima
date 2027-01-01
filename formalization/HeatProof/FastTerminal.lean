module

public import HeatProof.IncrementTerminal

/-!
# Verifying the terminal order condition for an allegedly fast difference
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
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


theorem fast_terminal (D : Datum g) (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hc : 0 < c) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ b in atTop, ∀ {w : D.Well} {T z : ℝ} {X Y : ℝ → E g},
      w.Increment K T X Y → b+2 ≤ T →
      (∀ r ∈ Icc (b-1) (b+2), ‖deltaPath z X Y r‖ ≤ M*Real.exp (-θ*r)) →
      (∀ r ∈ Icc b (b+1), BoundedBy (Y r).2 C) →
      0 ≤ (deltaPath z X Y b).2 + c • D.P := by
  obtain ⟨L,hL,hx⟩ := AboveWall.dominates D.lower_P D.buffer_wall
  have hl := pulse_future (neg_neg_of_pos hθ) M 1
  have hj := (((hl.add ((hl.const_mul (Variation.coefficient D K)).const_mul 10)).const_mul
    (nashFactor g)).const_mul (sourceFactor D C)).const_mul 2
  have hu := hj.mul_const L
  simp only [mul_zero,zero_add,zero_mul] at hu
  filter_upwards [hu.eventually_le_const hc,eventually_ge_atTop (1:ℝ)] with b hb hi w T z X Y i ht hm hy
  let R := pulse (-θ) M 1 b
  have hr : 0 ≤ R := mul_nonneg hM (Real.exp_pos _).le
  have hh (r) (hs : r ∈ Icc (b-1) (b+2)) : ‖deltaPath z X Y r‖ ≤ R :=
    (hm r hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hs.1 (neg_nonpos.mpr hθ.le))) hM)
  let A := 2*(sourceFactor D C*smoothSize g R (Variation.coefficient D K*R))
  have ha : 0 ≤ A := by
    have := nashFactor_pos g
    have := Variation.coefficient_pos D hK
    have := zero_le_one.trans (sourceFactor_pos D hC)
    unfold A smoothSize
    positivity
  rw [← neg_le_iff_add_nonneg]
  have hl' : A • D.buffer ≤ c • D.P := by
    apply (ordered_smul ha hx).trans
    rw [← mul_smul]
    exact scale_mono D.price_pos hb
  exact (neg_le_neg hl').trans (by rw [← neg_smul];exact i.late_lower ht hi hr hh hC hy)

end Datum.Well
end HeatSelection.Switch
