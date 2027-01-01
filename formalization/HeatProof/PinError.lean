module

public import HeatProof.Pin

/-!
# Residuals after time multiplication and absorption at small slope
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}

theorem pairSq_smul (c : ℝ) (x p : H g) : pairSq (c • x) (c • p) = c^2*pairSq x p := by
  simp only [pairSq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_add]

theorem add_norm_sq {E : Type} [NormedAddCommGroup E] (x y : E) :
    ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le

theorem sub_norm_sq {E : Type} [NormedAddCommGroup E] (x y : E) :
    ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by simpa [sub_eq_add_neg] using add_norm_sq x (-y)

section Point
variable (hg : Allowed g) (D : Linearized P a b) (σ : ℝ) (x p v q h l : H g)

theorem forwardR_smul (c d : ℝ) :
    forwardR hg D σ (c • x) (c • p) (d • x + c • v) (c • h) =
    d • x + c • forwardR hg D σ x p v h := by
  simp only [forwardR,map_smul,smul_comm σ c,smul_add,smul_sub]
  abel

theorem backwardR_smul (c d : ℝ) :
    backwardR D σ (c • x) (c • p) (d • p + c • q) (c • l) =
    -(d • p) + c • backwardR D σ x p q l := by
  simp only [backwardR,map_smul,smul_comm (-σ) c,smul_add,smul_sub,smul_neg]
  abel

theorem residual_scale (c d : ℝ) :
    pairSq (forwardR hg D σ (c • x) (c • p) (d • x + c • v) (c • h))
      (backwardR D σ (c • x) (c • p) (d • p + c • q) (c • l)) ≤
    2*d^2*pairSq x p + 2*c^2*pairSq (forwardR hg D σ x p v h) (backwardR D σ x p q l) := by
  rw [forwardR_smul,backwardR_smul]
  refine (add_le_add (add_norm_sq _ _) (add_norm_sq _ _)).trans_eq ?_
  simp only [pairSq,norm_neg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem pin_residual (hμ : 0 < μ) (hC : 0 < C) (h₀ : 12*C*μ^2 ≤ 1)
    (s T t : ℝ) (hr : pairSq (forwardR hg D σ x p v h) (backwardR D σ x p q l) ≤ μ^2*pairSq x p) :
    let c := pin μ s T t
    let d := pinSlope μ s T t
    C * pairSq (forwardR hg D σ (c • x) (c • p) (d • x + c • v) (c • h))
      (backwardR D σ (c • x) (c • p) (d • p + c • q) (c • l)) ≤
      (1/2:ℝ)*(c^2*pairSq x p) + 2*(shell μ s T t ^ 2 * pairSq x p) := by
  dsimp only
  let E := pairSq x p
  have hE : 0 ≤ E := pairSq_nonneg _ _
  refine (mul_le_mul_of_nonneg_left (residual_scale _ _ _ _ _ _ _ _ _ _ _) hC.le).trans ?_
  have hd := pin_slope_bound hμ.le s T t
  have h₁ := mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sq_nonneg (pin μ s T t)) hE)
  have h₂ := mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sq_nonneg (shell μ s T t)) hE)
  unfold E at *
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg (shell μ s T t)) hE,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hC.le hE),
    mul_le_mul_of_nonneg_left hr (mul_nonneg hC.le (sq_nonneg (pin μ s T t)))]

end Point

end HeatSelection
