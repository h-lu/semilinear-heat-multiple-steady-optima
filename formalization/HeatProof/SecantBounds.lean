module

public import HeatProof.OffAxis

/-!
# Exact scalar bounds for the secant remainder
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


theorem shape_dist (x y : ℝ) : |shape x-shape y| ≤ |x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using shape_lip.dist_le_mul x y

theorem slope_dist (x y : ℝ) : |slope x-slope y| ≤ |x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using slope_lip.dist_le_mul x y

theorem shape_rest (x y : ℝ) :
    2*root x*(shape y-shape x-slope x*(y-x)) = (y-x)^2-(shape y-shape x)^2 := by
  have hs : root x*slope x = x := by rw [slope,mul_div_cancel₀ _ (root_pos _).ne']
  rw [mul_sub,mul_assoc 2 _ (slope x * _),← mul_assoc (root x),hs]
  simp only [shape]
  linarith only [root_sq x,root_sq y]

theorem shape_rest_le (x y : ℝ) :
    |shape y-shape x-slope x*(y-x)| ≤ (y-x)^2 := by
  have he := shape_rest x y
  have hn : (shape y-shape x)^2 ≤ (y-x)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (shape_dist y x) 2
  apply (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 2*root x by linarith [root_ge x])).trans
  rw [← abs_of_pos (mul_pos two_pos (root_pos x)),← abs_mul,
    he,abs_of_nonneg (sub_nonneg.mpr hn)]
  exact sub_le_self _ (sq_nonneg _)

theorem secant_mul (x : ℝ) : secant x*(root x+1) = x :=
  div_mul_cancel₀ _ (add_pos (root_pos _) one_pos).ne'

theorem secant_decomp (x y : ℝ) :
    (secant y-secant x)*(root y+1) = (y-x) - secant x*(shape y-shape x) := by
  rw [sub_mul,secant_mul]
  simp only [shape]
  linarith only [secant_mul x]

theorem secant_dist (x y : ℝ) : |secant x-secant y| ≤ |x-y| := by
  have hh := (abs_sub (x-y) (secant y*(shape x-shape y)))
  rw [abs_mul] at hh
  have ht := hh.trans (add_le_add le_rfl
    ((mul_le_of_le_one_left (abs_nonneg _) (secant_bound _)).trans (shape_dist _ _)))
  rw [← secant_decomp,abs_mul,abs_of_pos (add_pos (root_pos _) one_pos)] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (root_ge x) (abs_nonneg (secant x-secant y))]

theorem secant_near {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1) :
    |y-x| ≤ 6*|secant y-secant x| := by
  have hr : root y + 1 ≤ 3 := by linarith only [shape_le y,hy,show shape y = root y-1 from rfl]
  have he := eq_sub_iff_add_eq.mp (secant_decomp x y)
  calc
    _ = |(secant y-secant x)*(root y+1)+secant x*(shape y-shape x)| := by rw [he]
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (add_pos (root_pos _) one_pos)]
      have ht := mul_le_mul ((secant_le x).trans hx) (shape_dist y x)
        (abs_nonneg _) (by norm_num)
      have hh := mul_le_mul_of_nonneg_left hr (abs_nonneg (secant y-secant x))
      have hl := abs_add_le ((secant y-secant x)*(root y+1)) (secant x*(shape y-shape x))
      rw [he,abs_mul,abs_mul,abs_of_pos (add_pos (root_pos _) one_pos)] at hl
      linarith only [ht,hh,hl]

end HeatSelection.Switch
