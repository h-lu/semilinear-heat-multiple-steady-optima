module

public import HeatProof.TrackingDifference

/-!
# A small Lipschitz extension of the cubic defect near zero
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

namespace Local
variable {a b c x y r L K A M : ℝ}


def clamp (a x : ℝ) := min (max x (-a)) a

theorem clamp_lip (a : ℝ) : LipschitzWith 1 (clamp a) :=
  (LipschitzWith.id.max_const _).min_const _

theorem clamp_eq (h : |x| ≤ a) : clamp a x = x := by
  rw [clamp,max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]

theorem clamp_bound (h : 0 ≤ a) (x : ℝ) : |clamp a x| ≤ a :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self h),min_le_right _ _⟩

theorem bend_pos (x : ℝ) : 0 < bend x := by
  have hr := root_pos x
  unfold bend
  positivity

theorem bend_bound (x : ℝ) : |bend x| ≤ 1 := by
  rw [abs_of_pos (bend_pos x),bend]
  exact div_le_self zero_le_one (one_le_pow₀ (root_ge _))

theorem bend_deriv (x : ℝ) : HasDerivAt bend (-3*slope x/root x^4) x := by
  have hh := ((root_deriv x).pow 3).inv (pow_ne_zero 3 (root_pos _).ne')
  have hr := root_pos x
  unfold bend
  simp only [one_div]
  convert hh using 1
  norm_num
  field_simp

theorem bend_deriv_le (h : |x| ≤ a) : ‖deriv bend x‖ ≤ 3*a := by
  rw [(bend_deriv x).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (pow_pos (root_pos x) 4)]
  exact (div_le_self (by positivity) (one_le_pow₀ (root_ge x))).trans
    (mul_le_mul_of_nonneg_left ((slope_le x).trans h) (by norm_num))

theorem bend_lip : LipschitzWith 3 bend := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (bend_deriv x).differentiableAt)
  intro x
  have hh : ‖deriv bend x‖ ≤ (3:ℝ) := by
    rw [(bend_deriv x).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (pow_pos (root_pos x) 4)]
    exact (div_le_self (by positivity) (one_le_pow₀ (root_ge x))).trans
      (mul_le_of_le_one_right (by norm_num) (slope_bound x))
  exact_mod_cast hh

theorem bend_diff (hx : |x| ≤ a) (hy : |y| ≤ a) :
    |bend x-bend y| ≤ 3*a*|x-y| := by
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (bend_deriv r).differentiableAt)
    (fun r hr => bend_deriv_le (abs_le.mpr hr)) (convex_Icc (-a) a)
    (abs_le.mp hy) (abs_le.mp hx)

def trimmed (a x : ℝ) := 1-bend (clamp a x)

theorem trimmed_lip (ha : 0 ≤ a) (x y : ℝ) :
    |trimmed a x-trimmed a y| ≤ 3*a*|x-y| := by
  rw [trimmed,trimmed,sub_sub_sub_cancel_left,abs_sub_comm]
  apply (bend_diff (clamp_bound ha _) (clamp_bound ha _)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (clamp_lip a).dist_le_mul x y

theorem trimmed_bound (ha : 0 ≤ a) (x : ℝ) : |trimmed a x| ≤ 3*a*a := by
  have h := bend_diff (show |(0:ℝ)| ≤ a by simpa using ha) (clamp_bound ha x)
  rw [bend_zero,zero_sub,abs_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left (clamp_bound ha _) (by positivity))

end Local
end HeatSelection.Switch
