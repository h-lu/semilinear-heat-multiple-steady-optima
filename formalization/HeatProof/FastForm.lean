module

public import HeatProof.FastAdjoint

/-!
# A bounded quadratic form strictly increasing on the fast space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


abbrev Form (g : Geometry) := E g →L[ℝ] E g →L[ℝ] ℝ
abbrev Component (g : Geometry) := E g →L[ℝ] H g

def form (A B : Component g) : Form g := (innerSL ℝ).bilinearComp A B
def rateForm (B : Form g) (X Y : E g) := B X Y + B Y X

theorem form_apply (A B : Component g) (X Y : E g) :
    form A B X Y = ⟪A X,B Y⟫_ℝ := rfl

def stateForm (g : Geometry) : Form g :=
  form (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _)

def dualForm (g : Geometry) : Form g :=
  form (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)

theorem stateForm_eq (X Y : E g) : stateForm g X Y = ⟪X.1,Y.1⟫_ℝ := rfl
theorem dualForm_eq (X Y : E g) : dualForm g X Y = ⟪X.2,Y.2⟫_ℝ := rfl

namespace Bounds
variable {D} (b : Bounds D)

def weightForm (c : ℝ) : Form g :=
  let A := ContinuousLinearMap.fst ℝ (H g) (H g)
  let B := ContinuousLinearMap.snd ℝ (H g) (H g)
  form A (B-b.refPair.Q.comp A) + c • form (B.comp D.transverse) (B.comp D.transverse)

theorem weight_apply (c : ℝ) (X Y : E g) : b.weightForm c X Y =
    ⟪X.1,Y.2-b.refPair.Q Y.1⟫_ℝ + c*⟪(D.transverse X).2,(D.transverse Y).2⟫_ℝ := rfl

theorem weight_rate (c : ℝ) (X Y : E g) : rateForm (b.weightForm c) X Y =
    b.deficit X Y + 2*c*⟪(D.transverse X).2,(D.transverse Y).2⟫_ℝ := by
  rw [rateForm,b.weight_apply,b.weight_apply,inner_sub_right,inner_sub_right,
    ← b.refPair.diag.symm,real_inner_comm (D.transverse Y).2 (D.transverse X).2,
    real_inner_comm X.2 Y.1,real_inner_comm (b.refPair.Q X.1) Y.1,deficit]
  ring

include b in
theorem weight_lower :
    ∃ (B : Form g) (c : ℝ), 0 < c ∧ ∀ ⦃X Y : E g⦄, Graph D.ref X Y →
      c*‖D.transverse X‖^2 ≤ rateForm B X Y := by
  obtain ⟨C,hC,he⟩ := b.adjoint_gap
  obtain ⟨k,hk,ht⟩ := b.projected_gap
  let z := 1/(2*C)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨b.weightForm z,min (k/2) z,lt_min (half_pos hk) hz,?_⟩
  intro X Y h
  have h₁ := mul_le_mul_of_nonneg_left (he h) hz.le
  rw [mul_add z _ _,← mul_assoc z C,show z*C=1/2 by unfold z;field_simp] at h₁
  rw [b.weight_rate,Prod.norm_def]
  rcases le_total ‖(D.transverse X).1‖ ‖(D.transverse X).2‖ with hs|hs
  · rw [max_eq_right hs]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
    linarith only [h₁,b.nonnegative h]
  rw [max_eq_left hs]
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
  linarith only [h₁,ht h,mul_nonneg hz.le (sq_nonneg ‖(D.transverse X).2‖)]

end Bounds

theorem fast_form :
    ∃ (B : Form g) (c : ℝ), 0 < c ∧ ∀ ⦃X Y : E g⦄, Graph D.ref X Y →
      D.IsFast X → c*‖X‖^2 ≤ rateForm B X Y := by
  obtain ⟨b⟩ := D.bounds
  obtain ⟨B,c,hc,he⟩ := b.weight_lower
  refine ⟨B,c/(1+‖D.fast‖^2),by positivity,?_⟩
  intro X Y h hx
  have ha := D.fast.le_opNorm (D.transverse X)
  rw [D.recover hx] at ha
  apply le_trans _ (he h)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) ha 2
  rw [mul_pow] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hc.le,mul_nonneg hc.le (sq_nonneg ‖D.transverse X‖)]

end Datum
end HeatSelection.Switch
