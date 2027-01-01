module

public import HeatProof.DensitySlope

/-!
# Quartic lower bound in the principal direction and transverse errors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Loss
variable {n v x y s a z d : ℝ}


def adjustment (z d : ℝ) := (z/d)^2*(3-2*(z/d))

variable {α B S : ℝ}

theorem small_axis (hd : 0 < d) (hn : 0 ≤ n) (hx : |d*a| ≤ 1/2) (hs : |z*a| ≤ 1)
    (ht : |tilt n v (d*a)| ≤ α) :
    adjustment z d * value n v (d*a) (d*a) + (z*(z-d))^2*((n/36-2*α)*a^4)
      ≤ value n v (d*a) (z*a) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (secant_near hx hs) 2
  rw [sq_abs,mul_pow,sq_abs] at h₁
  have h₂ := mul_le_mul ht (inc_error (d*a) (z*a)) (abs_nonneg _) ((abs_nonneg _).trans ht)
  rw [← abs_mul] at h₂
  have h₃ := (neg_le_abs _).trans h₂
  rw [axial n v a z d hd,adjustment]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg (z*a)) hn),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (z*a))]

theorem local_bound (hd : 0 < d) (hn : 0 ≤ n) (hx : |d*a| ≤ 1/2) (hs : |z*a| ≤ 1)
    (ha : n*(|d*a|+|z*a|)+6*|v| ≤ α) (hb : |a| ≤ B) (hS : |S| ≤ a^2) (y : ℝ) :
    adjustment z d * value n v (d*a) (d*a) +
      (z*(z-d))^2*(n*S^2/36-3*α*B^2*a^2) - 2*α*(y-z*a)^2 ≤ value n v (d*a) y := by
  have h₀ := mul_nonneg hn (abs_nonneg (z*a))
  have hp : 0 ≤ α := le_trans (by positivity) ha
  have ht : |tilt n v (d*a)| ≤ α := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hn]
    linarith only [ha,mul_le_mul_of_nonneg_left (secant_le (d*a)) hn,h₀,abs_nonneg v]
  have h₁ := small_axis hd hn hx hs ht
  have h₂ := linear_error (a := a) (d := d) (z := z) (v := v) (α := α) hn
    (by linarith only [ha,abs_nonneg v]) y
  have h₃ := tangent n v (d*a) (z*a) y hn
  have hw := mul_le_mul_of_nonneg_right
    (show n*|d*a|+6*|v| ≤ α by linarith only [ha,h₀]) (sq_nonneg (y-z*a))
  have h₄ : S^2 ≤ a^4 := by
    simpa only [sq_abs,← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hS 2
  have h₅ : a^4 ≤ B^2*a^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at ht
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg a)]
  linarith only [h₁,h₂,h₃,hw,mul_le_mul_of_nonneg_left h₄
    (mul_nonneg (sq_nonneg (z*(z-d))) hn),mul_le_mul_of_nonneg_left h₅
      (mul_nonneg (sq_nonneg (z*(z-d))) hp)]

end Loss
end HeatSelection.Switch
