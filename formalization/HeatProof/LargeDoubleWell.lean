module

public import HeatProof.LocalDoubleWell

/-!
# Quadratic control away from the small principal amplitudes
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


variable {η B S δ τ R : ℝ}

def saturation (δ B : ℝ) := (δ/(2+δ*B))^2

theorem saturation_pos (hδ : 0 < δ) (hB : 0 ≤ B) : 0 < saturation δ B := by
  unfold saturation; positivity

theorem large_axis (hδ : 0 < δ) (hz : δ ≤ |z|) (hb : |a| ≤ B) (hS : |S| ≤ a^2) :
    saturation δ B * z^2 * S^2 ≤ shape (z*a)^2 := by
  have hB := (abs_nonneg _).trans hb
  have he : δ/(2+δ*B) ≤ |z|/(root (z*a)+1) := by
    rw [div_le_div_iff₀ (by positivity) (add_pos (root_pos _) one_pos)]
    have hh := shape_le (z*a)
    rw [shape,abs_mul] at hh
    linarith only [hz,mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg z))) hδ.le]
  have hh := mul_le_mul he hS (abs_nonneg _) (div_nonneg (abs_nonneg _) (by linarith [root_pos (z*a)]))
  have ht := mul_le_mul_of_nonneg_left hh (abs_nonneg z)
  rw [← mul_assoc |z| (|z| / _),← mul_div_assoc,← sq,sq_abs,div_mul_eq_mul_div (z^2),← mul_pow,
    ← shape_mul,mul_div_cancel_right₀ _ (add_pos (root_pos _) one_pos).ne'] at ht
  have hm := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at hm
  unfold saturation
  linarith only [hm]

theorem shape_shift (s y : ℝ) : (shape s)^2/2 - (y-s)^2 ≤ (shape y)^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (shape_dist y s) 2
  rw [sq_abs,sq_abs] at hh
  linarith only [hh,sq_nonneg (2*shape y-shape s)]

theorem large_bound (hn : 0 ≤ n) (hr : n ≤ R) (hδ : 0 < δ) (hz : δ ≤ |z|)
    (hb : |a| ≤ B) (hS : |S| ≤ a^2) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (ha : n*|x|+4*|v| ≤ η) (y : ℝ) :
    z^2*(τ*saturation δ B*(n*S^2)/2-2*η*a^2) -
      (τ*R+2*η)*(y-z*a)^2 ≤ value n v x y := by
  have hp : 0 ≤ η := le_trans (by positivity) ha
  have hw : y^2 ≤ 2*(z^2*a^2+(y-z*a)^2) := by linarith only [sq_nonneg (y-2*z*a)]
  linarith only [far n v x y hn,mul_le_mul_of_nonneg_right ha (sq_nonneg y),
    mul_le_mul_of_nonneg_left hw hp,
    mul_le_mul_of_nonneg_left hr (mul_nonneg ht (sq_nonneg (y-z*a))),
    mul_le_mul_of_nonneg_left (large_axis hδ hz hb hS) (mul_nonneg ht hn),
    mul_le_mul_of_nonneg_left (shape_shift (z*a) y) (mul_nonneg ht hn),
    mul_le_mul_of_nonneg_right ht' (mul_nonneg hn (sq_nonneg (shape y)))]

end Loss
end HeatSelection.Switch
