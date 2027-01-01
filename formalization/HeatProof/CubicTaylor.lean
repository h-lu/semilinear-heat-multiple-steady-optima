module

public import HeatProof.ResponseExpansion

/-!
# A uniform cubic remainder on bounded state ranges
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T R M C B J K L ε δ ν : ℝ}
    {u v : U g} {V : Input g} {y z w p q h l F : Path g}
    {D : Linearized P a b} {hp : Model P}

def ThirdBound (P : Problem g) (R C : ℝ) :=
  ∀ a x : ℝ, |a| ≤ R → |x| ≤ R →
    |2 * rem₁ P.f a x - deriv (deriv P.f) a * (x-a)^2| ≤ C * |x-a|^3

theorem rem₁_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a x : ℝ, |a| ≤ R → |x| ≤ R → |rem₁ f a x| ≤ C * |x-a|^2 := by
  have hs : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  obtain ⟨K,hK⟩ := hs.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  refine ⟨K,K.coe_nonneg,?_⟩
  intro a b ha hb
  have hD (s : ℝ) : HasDerivAt (fun r => f r - deriv f a * r)
      (deriv f s - deriv f a) s := by
    simpa only [mul_one] using! ((hf.differentiable (by norm_num) s).hasDerivAt.sub
      ((hasDerivAt_id' s).const_mul (deriv f a)))
  have h : ‖(f b - deriv f a * b) - (f a - deriv f a * a)‖ ≤
      K * ‖b-a‖ * ‖b-a‖ := by
    refine (convex_uIcc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hD s).hasDerivWithinAt) (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
    have h₁ := abs_le.mp ha
    have h₂ := abs_le.mp hb
    change s ∈ uIcc a b at hs
    rw [← dist_eq_norm,← dist_eq_norm]
    refine (hK.dist_le_mul _ (uIcc_subset_Icc h₁ h₂ hs) _ h₁).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [dist_comm b]
    exact Real.dist_le_of_mem_uIcc hs left_mem_uIcc
  rw [show f b - deriv f a * b - (f a - deriv f a * a) =
    rem₁ f a b by unfold rem₁;ring,mul_assoc,← sq] at h
  exact h

theorem Model.third_bound (hp : Model P) (R : ℝ) : ∃ C, 0 ≤ C ∧ ThirdBound P R C := by
  obtain ⟨K,hK,h⟩ := rem₁_bound (hp.smooth.deriv' (n := 2)) R
  refine ⟨2*K,by positivity,fun a x ha hx => ?_⟩
  let F (r : ℝ) := 2*rem₁ P.f a r - deriv (deriv P.f) a * (r-a)^2
  have hD (s : ℝ) : HasDerivAt F (2*rem₁ (deriv P.f) a s) s := by
    have he := (hasDerivAt_id' s).sub_const a
    have hi := ((hp.smooth.differentiable (by norm_num) s).hasDerivAt.sub_const (P.f a)).sub
      (he.const_mul (deriv P.f a))
    convert (hi.const_mul 2).sub ((he.pow 2).const_mul (deriv (deriv P.f) a)) using 1
    · rfl
    unfold rem₁
    ring
  have h₁ : ‖F x-F a‖ ≤ (2*K*|x-a|^2)*‖x-a‖ := by
    refine (convex_uIcc (𝕜 := ℝ) a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hD s).hasDerivWithinAt) (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
    change s ∈ uIcc a x at hs
    have hu := Real.dist_le_of_mem_uIcc hs left_mem_uIcc
    rw [dist_comm a x,Real.dist_eq,Real.dist_eq] at hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos two_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h a s ha (abs_le.mpr (uIcc_subset_Icc (abs_le.mp ha)
      (abs_le.mp hx) hs))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu 2)
        hK)) zero_le_two
  rw [show F a = 0 by simp [F,rem₁],sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc (2*K),
    ← pow_succ] at h₁
  exact h₁

end HeatSelection
