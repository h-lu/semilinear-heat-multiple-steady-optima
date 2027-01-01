module

public import HeatProof.SecantForm

/-!
# A mixed form controlling the two physical end conditions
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
variable {D : Datum g} {H₀ K c α C : ℝ} {J X Y F : E g}

namespace Bounds
variable (b : Bounds D) {A M : ℝ}


def flux (A : ℝ) : Form g :=
  let B := ContinuousLinearMap.snd ℝ (H g) (H g)
  A • b.weightForm 0 + (4:ℝ) • form (B.comp D.transverse) (B.comp D.transverse)

theorem flux_apply (A : ℝ) (X Y : E g) : b.flux A X Y =
    A*⟪X.1,Y.2-b.refPair.Q Y.1⟫_ℝ+4*⟪(D.transverse X).2,(D.transverse Y).2⟫_ℝ := by
  simp only [flux,add_apply,smul_apply,smul_eq_mul,b.weight_apply,zero_mul,add_zero]
  rfl

theorem flux_rate (A : ℝ) (X Y : E g) : rateForm (b.flux A) X Y =
    A*b.deficit X Y+8*⟪(D.transverse X).2,(D.transverse Y).2⟫_ℝ := by
  have he := b.weight_rate 0 X Y
  simp only [rateForm,b.weight_apply,mul_zero,zero_mul,add_zero] at he
  rw [rateForm,b.flux_apply,b.flux_apply,real_inner_comm (D.transverse Y).2 (D.transverse X).2,
    ← he]
  ring

theorem flux_size (A : ℝ) (X : E g) :
    |b.flux A X X| ≤ ‖b.flux A‖ * ‖X‖ * ‖D.transverse X‖ := by
  have he : b.flux A X D.axisPair = 0 := by
    rw [b.flux_apply,D.transverse_eq D.axisPair,D.read_axis,one_smul,sub_self,Prod.snd_zero,
      inner_zero_right,axisPair,b.refPair.apply,sub_self,inner_zero_right]
    ring
  have hh := form_norm (b.flux A) X (D.transverse X)
  rwa [show b.flux A X (D.transverse X) = b.flux A X X by
    rw [D.transverse_eq,map_sub,map_smul,he,smul_zero,sub_zero]] at hh

theorem ratio_inner (x : H g) : b.bottom * ‖x‖^2 ≤ ⟪x,b.refPair.Q x⟫_ℝ := by
  rw [norm_sq_L2,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae ((norm_sq_integrable (Lp.memLp x)).const_mul _) (L2.integrable_inner _ _)
  filter_upwards [b.refPair.quotient,b.refPair.action x] with ξ hq he
  rw [he,Real.inner_apply,Real.norm_eq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_right hq.1 (sq_nonneg (x ξ))]

def readSize (D : Datum g) := ‖D.Y‖/‖D.Y‖^2

theorem read_bound (D : Datum g) (X : E g) : |D.read X| ≤ readSize D*‖X.1‖ := by
  rw [D.read_formula,abs_div,abs_of_nonneg (sq_nonneg ‖D.Y‖),readSize,div_mul_eq_mul_div,mul_comm]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)

theorem axis_bound (D : Datum g) (X : E g) :
    ‖D.read X • D.P‖^2 ≤ (readSize D)^2*‖D.P‖^2*‖X.1‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow]
  have he := pow_le_pow_left₀ (abs_nonneg _) (read_bound D X) 2
  rw [mul_pow] at he
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖D.P‖)]

theorem flux_terminal (ha : 0 ≤ A) (hl : 4*(readSize D)^2*‖D.P‖^2 ≤ A*b.bottom)
    (hx : X.2 = 0) : b.flux A X X ≤ 0 := by
  rw [b.flux_apply,D.transverse_eq,Prod.snd_sub,Prod.smul_snd,hx,axisPair,zero_sub,zero_sub,
    inner_neg_right,real_inner_self_eq_norm_sq,norm_neg]
  linarith only [axis_bound D X,mul_le_mul_of_nonneg_left (b.ratio_inner X.1) ha,
    mul_le_mul_of_nonneg_right hl (sq_nonneg ‖X.1‖)]

end Bounds
end Datum
end HeatSelection.Switch
