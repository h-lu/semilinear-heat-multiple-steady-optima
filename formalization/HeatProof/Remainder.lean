module

public import HeatProof.Stretch

/-!
# Quadratic Taylor estimate against an essentially bounded adjoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}
variable {d θ M L S : ℝ}

def TaylorBound (P : Problem g) (R L : ℝ) : Prop :=
  ∀ a b : ℝ, |a| ≤ R → |b| ≤ R →
    |P.f b - P.f a - deriv P.f a * (b-a)| ≤ L * |b-a|^2

theorem Model.taylor_bound (hp : Model P) (R : ℝ) :
    ∃ L, 0 ≤ L ∧ TaylorBound P R L := by
  have hs : ContDiff ℝ 2 (deriv P.f) := hp.smooth.deriv' (n := 2)
  obtain ⟨K,hK⟩ := hs.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  refine ⟨K,K.coe_nonneg,?_⟩
  intro a b ha hb
  have hD (s : ℝ) : HasDerivAt (fun r => P.f r - deriv P.f a * r)
      (deriv P.f s - deriv P.f a) s := by
    simpa only [mul_one] using! ((hp.smooth.differentiable (by norm_num) s).hasDerivAt.sub
      ((hasDerivAt_id' s).const_mul (deriv P.f a)))
  have h : ‖(P.f b - deriv P.f a * b) - (P.f a - deriv P.f a * a)‖ ≤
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
  rw [show P.f b - deriv P.f a * b - (P.f a - deriv P.f a * a) =
    P.f b - P.f a - deriv P.f a * (b-a) by ring,mul_assoc,← sq] at h
  exact h

theorem TaylorBound.pair {B J D E : H g} (ht : TaylorBound P R L)
    (hc : BoundedBy c R) (hx : BoundedBy x R)
    (hj : Reaction P c J) (hb : Reaction P x B) (ha : BoundedBy D A)
    (he : ∀ᵐ ξ ∂dx g, E ξ = deriv P.f (c ξ) * D ξ) :
    |⟪D,B-J⟫_ℝ - ⟪E,x-c⟫_ℝ| ≤ A*L * ‖x-c‖^2 := by
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner D (B-J))
    (L2.integrable_inner E (x-c)),norm_sq_L2,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((norm_sq_integrable (Lp.memLp (x-c))).const_mul _)
  filter_upwards [hc,hx,hj,hb,ha,he,Lp.coeFn_sub B J,Lp.coeFn_sub x c] with ξ hc' hx'
    h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Real.inner_apply,h₅,h₆,Pi.sub_apply,h₁,h₂,h₄,Real.norm_eq_abs]
  rw [show D ξ * (P.f (x ξ) - P.f (c ξ)) - deriv P.f (c ξ) * D ξ * (x ξ - c ξ) =
    D ξ * (P.f (x ξ) - P.f (c ξ) - deriv P.f (c ξ) * (x ξ - c ξ)) by ring,abs_mul,mul_assoc]
  exact mul_le_mul h₃ (ht _ _ hc' hx') (abs_nonneg _) ((abs_nonneg _).trans h₃)

end HeatSelection
