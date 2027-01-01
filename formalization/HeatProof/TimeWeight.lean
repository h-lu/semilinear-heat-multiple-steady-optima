module

public import HeatProof.TimeCarleman

/-!
# A terminal-vanishing time weight with a positive logarithmic second derivative away from the end
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s t T τ σ : ℝ} {c d e : ℝ → ℝ} {y v h : Path g}

namespace EndWeight

def val (τ T t : ℝ) := (T-t)*Real.exp (τ*(T-t)^2)
def rate (τ T t : ℝ) := -(1+2*τ*(T-t)^2)*Real.exp (τ*(T-t)^2)
def second (τ T t : ℝ) := (6*τ*(T-t)+4*τ^2*(T-t)^3)*Real.exp (τ*(T-t)^2)

theorem deriv_val (τ T t : ℝ) : HasDerivAt (val τ T) (rate τ T t) t := by
  have h := (hasDerivAt_id' t).const_sub T
  convert h.mul (((h.pow 2).const_mul τ).exp) using 1
  all_goals first | rfl | (simp [rate];ring)

theorem deriv_rate (τ T t : ℝ) : HasDerivAt (rate τ T) (second τ T t) t := by
  have h := (hasDerivAt_id' t).const_sub T
  convert ((((h.pow 2).const_mul (2*τ)).const_add 1).neg).mul
    (((h.pow 2).const_mul τ).exp) using 1
  all_goals first | rfl | (simp [second];ring)

def factor (τ T t : ℝ) := (2*τ*(T-t)^2-1)*Real.exp (2*τ*(T-t)^2)

theorem factor_eq (τ T t : ℝ) :
    val τ T t * second τ T t - rate τ T t ^ 2 = factor τ T t := by
  unfold factor val second rate
  rw [show 2*τ*(T-t)^2 = 2*(τ*(T-t)^2) by ring,two_mul (τ * (T-t)^2),Real.exp_add]
  ring

theorem estimate (hy : Derivatives s T y v h) (hg : Allowed g)
    (ht : s ≤ T) (h₀ : y s = 0) (τ σ : ℝ) :
    (∫ t, factor τ T t * ‖y t‖^2 ∂dt s T) ≤
      ∫ t, val τ T t ^ 2 * ‖v t + σ • h t‖^2 ∂dt s T := by
  have hh := hy.time_weight hg ht h₀ (by simp [val]) σ (deriv_val τ T) (deriv_rate τ T)
    (by unfold second;fun_prop)
  simpa only [factor_eq] using hh

theorem remove {L : ℝ} (hτ : 0 < τ) (hl : L < 2*τ) (t : ℝ) :
    Real.exp (2*τ/(2*τ-L))*((2*τ-L)*(T-t)^2-1) ≤ factor τ T t - val τ T t ^ 2 * L := by
  have hd := sub_pos.mpr hl
  have he : factor τ T t - val τ T t ^ 2 * L =
      Real.exp (2*τ*(T-t)^2)*((2*τ-L)*(T-t)^2-1) := by
    unfold factor val
    rw [show 2*τ*(T-t)^2 = 2*(τ*(T-t)^2) by ring,two_mul (τ * (T-t)^2),Real.exp_add]
    ring
  rw [he,div_eq_mul_one_div]
  rcases le_total (1/(2*τ-L)) ((T-t)^2) with h₁ | h₁
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁
      (by positivity))) (sub_nonneg.mpr ((div_le_iff₀' hd).mp h₁))
  exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁
    (by positivity))) (sub_nonpos.mpr ((le_div_iff₀' hd).mp h₁))

end EndWeight
end HeatSelection
