module

public import HeatProof.TaylorSmall

/-!
# Exact pointwise residuals at a steady triple
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {a b x p v q h l F J z w : H g} {D : Linearized P a b} {hg : Allowed g}
    {μ R B : ℝ}

theorem forwardR_ae (D : Linearized P a b) (hf : Reaction P x F) (hj : Reaction P a J)
    (hx : v - h + F = -feedbackMap hg p) (ha : J - z = -feedbackMap hg b) :
    ∀ᵐ ξ ∂dx g, forwardR hg D 0 (x-a) (p-b) v (h-z) ξ = -rem₁ P.f (a ξ) (x ξ) := by
  have he : forwardR hg D 0 (x-a) (p-b) v (h-z) = D.Q (x-a) - (F-J) := by
    rw [forwardR,zero_smul,zero_add,map_sub (feedbackMap hg),← neg_eq_iff_eq_neg.mpr hx,← neg_eq_iff_eq_neg.mpr ha]
    abel
  rw [he]
  filter_upwards [hf,hj,D.potential (x-a),Lp.coeFn_sub (D.Q (x-a)) (F-J),Lp.coeFn_sub F J,
    Lp.coeFn_sub x a] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₄,h₅,h₆,Pi.sub_apply,h₃,h₁,h₂,rem₁]
  ring

theorem source_diff (P : Problem g) (x a : H g) (ξ : Space g) :
    source P x ξ - source P a ξ =
    (exterior g).indicator (fun _ => P.β) ξ * (x ξ - a ξ) := by
  by_cases h : ξ ∈ exterior g <;> simp [source,residual,h]
  ring

theorem backwardR_ae (D : Linearized P a b)
    (hx : ∀ᵐ ξ ∂dx g, -q ξ - l ξ + deriv P.f (x ξ) * p ξ = source P x ξ)
    (ha : ∀ᵐ ξ ∂dx g, -w ξ + deriv P.f (a ξ) * b ξ = source P a ξ) :
    ∀ᵐ ξ ∂dx g, backwardR D 0 (x-a) (p-b) q (l-w) ξ =
      -rem₂ P.f (a ξ) (x ξ) (b ξ) (p ξ) := by
  simp only [backwardR,neg_zero,zero_smul,zero_sub,← sub_eq_add_neg]
  filter_upwards [hx,ha,D.potential (p-b),D.weight (x-a),
    Lp.coeFn_sub (-q-(l-w)+D.Q (p-b)) (D.M (x-a)),
    Lp.coeFn_add (-q-(l-w)) (D.Q (p-b)),Lp.coeFn_sub (-q) (l-w),Lp.coeFn_sub l w,
    Lp.coeFn_neg q,Lp.coeFn_sub x a,Lp.coeFn_sub p b] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  simp only [h₅,h₆,h₇,h₈,h₉,h₃,h₄,h₁₀,h₁₁,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
    rem₂,rem₁,multiplier]
  linarith only [h₁,h₂,source_diff P x a ξ]

theorem pairSq_space {X Y : H g} :
    pairSq X Y = ∫ ξ, ‖X ξ‖^2 + ‖Y ξ‖^2 ∂dx g := by
  rw [pairSq,norm_sq_L2,norm_sq_L2,integral_add (norm_sq_integrable (Lp.memLp X))
    (norm_sq_integrable (Lp.memLp Y))]

theorem Model.relative (hp : Model P) (R : ℝ) (hB : 0 ≤ B) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃a x b p F J : H g⦄, BoundedBy a R → BoundedBy x R → BoundedBy b B →
      BoundedBy (x-a) δ → (∀ᵐ ξ ∂dx g, F ξ = -rem₁ P.f (a ξ) (x ξ)) →
      (∀ᵐ ξ ∂dx g, J ξ = -rem₂ P.f (a ξ) (x ξ) (b ξ) (p ξ)) →
      pairSq F J ≤ μ^2 * pairSq (x-a) (p-b) := by
  obtain ⟨δ,hδ,hh⟩ := hp.small_taylor R hB hμ
  refine ⟨δ,hδ,?_⟩
  intro a x b p F J ha hx hb he hf hj
  rw [pairSq_space,pairSq_space,← integral_const_mul]
  have hi (X Y : H g) := (norm_sq_integrable (Lp.memLp X)).add
    (norm_sq_integrable (Lp.memLp Y))
  refine integral_mono_ae (hi F J) ((hi (x-a) (p-b)).const_mul (μ^2)) ?_
  filter_upwards [ha,hx,hb,he,hf,hj,Lp.coeFn_sub x a,Lp.coeFn_sub p b] with
    ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₇,Pi.sub_apply] at h₄
  simp only [h₅,h₆,h₇,h₈,Pi.sub_apply,norm_neg]
  exact hh _ _ _ _ h₁ h₂ h₃ h₄

end HeatSelection
