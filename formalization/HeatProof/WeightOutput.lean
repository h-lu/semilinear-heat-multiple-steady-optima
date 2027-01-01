module

public import HeatProof.WeightLower

/-!
# The commutator cost of the time cutoff and the bounded potential
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman
variable {α τ s T c M L : ℝ} {y v h : Path g} {hg : Allowed g}

theorem weighted_potential (α τ : ℝ) {X V : H g}
    (h : ∀ᵐ ξ ∂dx g, |V ξ| ≤ L * |X ξ|) :
    ‖W g α τ V‖ ≤ L * ‖W g α τ X‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [W_ae g α τ V,W_ae g α τ X,h] with ξ hv hx he
  rw [hv,hx,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem cut_output (α τ : ℝ) (x v h : H g) (d c : ℝ) :
    output g α τ (W g α τ (c • x)) (d • x + c • v) (c • h) =
    d • W g α τ x + c • W g α τ (v-h) +
      (3*τ) • K g α (W g α τ (c • x)) := by
  rw [output,add_sub_assoc,← smul_sub,map_add,map_smul,map_smul]

theorem cut_cost {x v h : H g} {d : ℝ}
    (hτ : 1 ≤ τ) (hv : ∀ᵐ ξ ∂dx g, |(v-h) ξ| ≤ L * |x ξ|) :
    ‖output g α τ (W g α τ (c • x)) (d • x + c • v) (c • h)‖^2 ≤
    4*‖d • W g α τ x‖^2 + τ^2*(4*L^2+18*‖K g α‖^2)*‖W g α τ (c • x)‖^2 := by
  let Y := W g α τ (c • x)
  have hu : ‖c • W g α τ (v-h)‖ ≤ L * ‖Y‖ := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (weighted_potential _ _ hv) (norm_nonneg c)).trans_eq ?_
    unfold Y
    rw [map_smul,norm_smul,mul_left_comm]
  have hu' := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [mul_pow] at hu'
  have ht : 1 ≤ τ^2 := one_le_pow₀ hτ
  have h₁ := mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg L) (sq_nonneg ‖Y‖))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) ((K g α).le_opNorm Y) 2
  rw [mul_pow] at h₂
  rw [cut_output]
  refine (add_norm_sq _ _).trans ?_
  rw [norm_smul (3*τ),mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [add_norm_sq (d • W g α τ x) (c • W g α τ (v-h)),hu',h₁,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg τ)]

theorem lower_power {χ : ℝ → ℝ} (α : ℝ) (t : ℝ) (n : ℕ) (y : Path g) {d B : ℝ}
    (hd : |d| ≤ B) :
    ‖((↑(n+1:ℕ) : ℝ) * χ t ^ n * d) • W g α (↑(n+1:ℕ)) (y t)‖ ^ 2 ≤
      (↑(n+1:ℕ) : ℝ)^2 * (B^2*‖W g α 1‖^2) * ‖power α χ y n t‖^2 := by
  have he : ((↑(n+1:ℕ) : ℝ) * χ t ^ n * d) • W g α (↑(n+1:ℕ)) (y t) =
      ((↑(n+1:ℕ) : ℝ) * d) • W g α 1 (power α χ y n t) := by
    rw [W_succ,power,map_smul,smul_smul]
    congr 1
    ring
  rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) ((W g α 1).le_opNorm (power α χ y n t)) 2
  rw [mul_pow] at h₂
  rw [mul_assoc,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

end Carleman
end HeatSelection
