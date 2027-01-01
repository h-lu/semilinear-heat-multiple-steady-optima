module

public import HeatProof.CutPrimitives

/-!
# Scalar regularity estimates used in both shifted components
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


structure Profile (L K : ℝ) where
  val : ℝ → ℝ
  grad : ℝ → ℝ
  zero : val 0 = 0
  deriv : ∀ x, HasDerivAt val (grad x) x
  slope : ∀ x, |grad x| ≤ L
  change : ∀ x y, |grad x-grad y| ≤ K*|x-y|

namespace Profile
variable (p : Profile L K)

include p in
theorem nonneg : 0 ≤ L := (abs_nonneg _).trans (p.slope 0)

include p in
theorem second : 0 ≤ K := by simpa using (abs_nonneg _).trans (p.change 1 0)

theorem grad_lip : LipschitzWith ⟨K,p.second⟩ p.grad := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact p.change x y

theorem lip : LipschitzWith ⟨L,p.nonneg⟩ p.val := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (p.deriv z).hasDerivWithinAt) (fun z _ => p.slope z) convex_univ
      (mem_univ y) (mem_univ x)

theorem remain (h : |y-x| ≤ M) :
    |p.val y-p.val x-p.grad x*(y-x)| ≤ K*M*|y-x| := by
  have hi : uIcc x y ⊆ Icc (x-M) (x+M) := by
    have hm := (abs_nonneg _).trans h
    obtain ⟨ha,hb⟩ := abs_le.mp h
    exact uIcc_subset_Icc ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => p.val r-p.grad x*r) (f' := fun r => p.grad r-p.grad x)
    (C := K*M) (by
      intro r _
      have hd := (p.deriv r).sub ((hasDerivAt_id' r).const_mul (p.grad x))
      rw [mul_one] at hd
      exact hd.hasDerivWithinAt)
    (by intro r hr
        have h₁ := hi hr
        exact (p.change r x).trans (mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩) p.second))
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [mul_sub,← sub_sub_sub_comm]
  exact hh

end Profile

def curved : Profile 1 1 where
  val := shape
  grad := slope
  zero := shape_zero
  deriv := shape_deriv
  slope := slope_bound
  change x y := by simpa only [Real.dist_eq,NNReal.coe_one] using slope_lip.dist_le_mul x y

def tangent : Profile 1 3 where
  val := slope
  grad := bend
  zero := slope_zero
  deriv := slope_deriv
  slope := bend_bound
  change x y := by simpa only [Real.dist_eq,NNReal.coe_ofNat] using bend_lip.dist_le_mul x y

def capped : Profile 1 1 where
  val := saturate
  grad := ramp
  zero := saturate_eq (by simp)
  deriv := saturate_deriv
  slope := ramp_bound
  change x y := by simpa only [Real.dist_eq,NNReal.coe_one] using ramp_lip.dist_le_mul x y

def softened (ha : 0 ≤ a) : Profile (3*a*a) (3*a) where
  val := defect a
  grad := trimmed a
  zero := by simp [defect]
  deriv := defect_deriv a
  slope := trimmed_bound ha
  change := trimmed_lip ha

end Local
end HeatSelection.Switch
