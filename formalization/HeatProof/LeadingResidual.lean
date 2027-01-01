module

public import HeatProof.ScaledFields

/-!
# Common projection of the two limiting quadratic-scale residuals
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


def τ := D.amplitude⁻¹

def timesY : Op g := (multiply_exists (b := D.Y) (Lp.aestronglyMeasurable _) D.Y_bounded).choose

theorem timesY_eq : ActsAs D.timesY D.Y :=
  (multiply_exists (b := D.Y) (Lp.aestronglyMeasurable _) D.Y_bounded).choose_spec

theorem times_self : D.timesY D.Y = (2:ℝ) • D.Y₂ := by
  apply Lp.ext
  filter_upwards [D.timesY_eq D.Y,D.Y₂_ae,Lp.coeFn_smul (2:ℝ) D.Y₂] with ξ hh he hs
  rw [hh,hs,Pi.smul_apply,smul_eq_mul,he];ring

theorem scale_id : D.τ * D.cubicCoeff = D.quarticCoeff := by
  have := D.cubic_pos
  have := D.quartic_pos
  unfold τ amplitude
  field_simp

def residualLimit (i : Bool) : E g :=
  if i then (-(D.τ • D.Y₂),
    -((2*D.threshold) • D.mulN (D.timesY D.Y₂))+D.τ • D.timesY D.P)
  else (D.τ • D.Y₂,D.threshold • D.mulN (D.timesY D.Y₂)-D.τ • D.timesY D.P)

theorem leading_pair (i : Bool) : symp D.axisPair (D.residualLimit i) = -D.quarticCoeff := by
  have he : ⟪D.Y,D.mulN (D.timesY D.Y₂)⟫_ℝ = 2*D.moment D.Y₂ := by
    have hc : Diagonal D.mulN := ⟨_,D.mulN_ae⟩
    rw [hc.comm (show Diagonal D.timesY from ⟨_,D.timesY_eq⟩),← D.timesY_eq.symm,
      D.times_self,real_inner_smul_left,moment]
  have hp : ⟪D.Y,D.timesY D.P⟫_ℝ = 2*D.cubicCoeff := by
    rw [← D.timesY_eq.symm,D.times_self,real_inner_smul_left,cubicCoeff]
  have hh := D.scale_id
  unfold quarticCoeff at hh ⊢
  cases i <;>
    simp only [axisPair,residualLimit,↓reduceIte,Bool.false_eq_true,symp,inner_add_right,
      inner_sub_right,inner_neg_right,real_inner_smul_right,he,hp,real_inner_comm D.Y₂ D.P] <;>
    unfold cubicCoeff at * <;> linarith only [hh]

theorem leading_zero :
    ∀ᵐ ξ ∂dx g, (D.residualLimit false).1 ξ = D.τ*D.Y₂ ξ ∧
      (D.residualLimit false).2 ξ = D.threshold*D.N ξ*D.Y ξ*D.Y₂ ξ-D.τ*D.Y ξ*D.P ξ := by
  filter_upwards [Lp.coeFn_smul D.τ D.Y₂,
    Lp.coeFn_sub (D.threshold • D.mulN (D.timesY D.Y₂)) (D.τ • D.timesY D.P),
    Lp.coeFn_smul D.threshold (D.mulN (D.timesY D.Y₂)),Lp.coeFn_smul D.τ (D.timesY D.P),
    D.mulN_ae (D.timesY D.Y₂),D.timesY_eq D.Y₂,D.timesY_eq D.P] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [residualLimit,Bool.false_eq_true,↓reduceIte,h₁,h₂,h₃,h₄,h₅,h₆,h₇,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_assoc,and_self]

theorem leading_a :
    ∀ᵐ ξ ∂dx g, (D.residualLimit true).1 ξ = -(D.τ*D.Y₂ ξ) ∧
      (D.residualLimit true).2 ξ = -(D.threshold*D.N ξ*(D.Y ξ)^3)+D.τ*D.Y ξ*D.P ξ := by
  filter_upwards [Lp.coeFn_smul D.τ D.Y₂,Lp.coeFn_neg (D.τ • D.Y₂),
    Lp.coeFn_add (-((2*D.threshold) • D.mulN (D.timesY D.Y₂))) (D.τ • D.timesY D.P),
    Lp.coeFn_neg ((2*D.threshold) • D.mulN (D.timesY D.Y₂)),
    Lp.coeFn_smul (2*D.threshold) (D.mulN (D.timesY D.Y₂)),Lp.coeFn_smul D.τ (D.timesY D.P),
    D.mulN_ae (D.timesY D.Y₂),D.timesY_eq D.Y₂,D.timesY_eq D.P,D.Y₂_ae]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  simp only [residualLimit,↓reduceIte,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,
    Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul,true_and]
  ring

end Datum
end HeatSelection.Switch
