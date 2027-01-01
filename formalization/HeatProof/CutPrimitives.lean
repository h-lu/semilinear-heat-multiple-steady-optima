module

public import HeatProof.CutSlope

/-!
# Primitive cutoffs with globally Lipschitz first derivatives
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


def ramp (x : ℝ) := min (max (2-|x|) 0) 1

theorem ramp_lip : LipschitzWith 1 ramp := by
  have h : LipschitzWith 1 (fun x : ℝ => 2-|x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_left,abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub _ _
  exact (h.max_const _).min_const _

theorem ramp_bound (x : ℝ) : |ramp x| ≤ 1 := by
  have hh : 0 ≤ ramp x := le_min (le_max_right _ _) zero_le_one
  rw [abs_of_nonneg hh]
  exact min_le_right _ _

theorem ramp_eq (h : |x| ≤ 1) : ramp x = 1 :=
  min_eq_right ((by linarith only [h] : 1 ≤ 2-|x|).trans (le_max_left _ _))

theorem ramp_out (h : 2 ≤ |x|) : ramp x = 0 := by
  rw [ramp,max_eq_right (sub_nonpos.mpr h),min_eq_left zero_le_one]

def saturate (x : ℝ) := ∫ r in (0:ℝ)..x, ramp r

theorem saturate_deriv (x : ℝ) : HasDerivAt saturate (ramp x) x :=
  primitive_point ramp_lip.continuous 0 x

theorem saturate_eq (h : |x| ≤ 1) : saturate x = x := by
  have hi : uIcc 0 x ⊆ Icc (-1) 1 := uIcc_subset_Icc (by constructor <;> norm_num) (abs_le.mp h)
  rw [saturate,intervalIntegral.integral_congr (g := fun _ => (1:ℝ))
    (fun _ hr => ramp_eq (abs_le.mpr (hi hr))),intervalIntegral.integral_const]
  simp

theorem saturate_bound (x : ℝ) : |saturate x| ≤ 2 := by
  have he : saturate x = saturate (clamp 2 x) := by
    by_cases h : |x| ≤ 2
    · rw [clamp_eq h]
    have ho (y : ℝ) (hy : y ∈ uIcc (clamp 2 x) x) : ramp y = 0 := by
      apply ramp_out
      rcases not_and_or.mp (mt abs_le.mpr h) with h₁|h₂
      · have hx := le_of_not_ge h₁
        rw [clamp,max_eq_right hx,min_eq_left (by norm_num),uIcc_of_ge hx] at hy
        linarith only [hy.2,neg_le_abs y]
      have hx := le_of_not_ge h₂
      rw [clamp,min_eq_right (hx.trans (le_max_left _ _)),uIcc_of_le hx] at hy
      exact hy.1.trans (le_abs_self y)
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (ramp_lip.continuous.intervalIntegrable (μ := volume) (0:ℝ) (clamp 2 x))
      (ramp_lip.continuous.intervalIntegrable _ x)
    unfold saturate
    rw [← hh,intervalIntegral.integral_congr (a := clamp 2 x) (g := fun _ => 0) ho]
    simp
  rw [he,saturate,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (fun r _ => ramp_bound r)).trans
  simpa using clamp_bound (by norm_num : (0:ℝ) ≤ 2) x

def defect (a x : ℝ) := ∫ r in (0:ℝ)..x, trimmed a r

theorem trimmed_cont (a : ℝ) : Continuous (trimmed a) :=
  continuous_const.sub (bend_lip.continuous.comp (clamp_lip _).continuous)

theorem defect_deriv (a x : ℝ) : HasDerivAt (defect a) (trimmed a x) x :=
  primitive_point (trimmed_cont a) 0 x

theorem defect_eq (h : |x| ≤ a) : defect a x = x-slope x := by
  have hi : uIcc 0 x ⊆ Icc (-a) a := uIcc_subset_Icc
    (abs_le.mp (by simpa using (abs_nonneg _).trans h)) (abs_le.mp h)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => y-slope y)
    (by intro y hy
        rw [trimmed,clamp_eq (abs_le.mpr (hi hy))]
        exact (hasDerivAt_id' y).sub (slope_deriv y))
    ((trimmed_cont a).intervalIntegrable 0 x)
  simpa only [defect,slope_zero,sub_zero] using hh

end Local
end HeatSelection.Switch
