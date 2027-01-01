module

public import HeatProof.CubicTaylor

/-!
# Pairing the nonlinear remainder with the actual stationary adjoint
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

theorem obs_quadratic (P : Problem g) (d : H g) :
    ∃ q : H g, (∀ᵐ ξ ∂dx g, q ξ = (exterior g).indicator (fun _ => P.β) ξ * d ξ) ∧
      ⟪q,d⟫_ℝ = P.β * ‖observe g d‖^2 := by
  refine ⟨P.β • liftObs g (observe g d),?_,?_⟩
  · have he : ∀ᵐ ξ ∂(dx g).restrict (exterior g), observe g d ξ = d ξ := by
      rw [exterior_restrict]
      exact observe_ae d
    rw [ae_restrict_iff' (exterior_measurable g)] at he
    filter_upwards [he,Lp.coeFn_smul P.β (liftObs g (observe g d)),liftObs_ae (observe g d)]
      with ξ h₁ h₂ h₃
    rw [h₂,Pi.smul_apply,h₃,smul_eq_mul]
    by_cases h : ξ ∈ exterior g <;> simp [h,h₁]
  rw [real_inner_smul_left,liftObs_inner,real_inner_self_eq_norm_sq]

theorem ThirdBound.pair (ht : ThirdBound P R C) (D : Linearized P a b)
    (ha : BoundedBy a R) (hx : BoundedBy x R) (hb : BoundedBy b B)
    (hd : BoundedBy (x-a) δ) (hC : 0 ≤ C)
    {A G : H g} (hA : Reaction P a A) (hG : Reaction P x G) :
    |2*⟪b,D.Q (x-a)-(G-A)⟫_ℝ + P.β*‖observe g (x-a)‖^2 - ⟪x-a,D.M (x-a)⟫_ℝ| ≤
      B*C*δ*‖x-a‖^2 := by
  obtain ⟨f,hf,he⟩ := obs_quadratic P (x-a)
  rw [← he,L2.inner_def,L2.inner_def,L2.inner_def,← integral_const_mul,
    ← integral_add ((L2.integrable_inner b (D.Q (x-a)-(G-A))).const_mul _)
      (L2.integrable_inner f (x-a)),
    ← integral_sub (((L2.integrable_inner b (D.Q (x-a)-(G-A))).const_mul _).add
      (L2.integrable_inner f (x-a))) (L2.integrable_inner (x-a) (D.M (x-a))),
    norm_sq_L2,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((norm_sq_integrable (Lp.memLp (x-a))).const_mul _)
  filter_upwards [ha,hx,hb,hd,hA,hG,hf,D.potential (x-a),D.weight (x-a),
    Lp.coeFn_sub (D.Q (x-a)) (G-A),Lp.coeFn_sub G A,Lp.coeFn_sub x a]
      with ξ ha hx hb hd hA hG hf hQ hM h₁ h₂ h₃
  rw [h₃,Pi.sub_apply] at hd
  have hj := mul_le_mul hb (ht _ _ ha hx) (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h₄ : 0 ≤ B := (abs_nonneg _).trans hb
  have h₅ := mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg h₄ hC) (sq_nonneg |x ξ-a ξ|))
  simp only [Real.inner_apply,h₁,h₂,h₃,Pi.sub_apply,hA,hG,hf,hQ,hM,Real.norm_eq_abs,multiplier]
  convert (show |-b ξ * (2*rem₁ P.f (a ξ) (x ξ) -
    deriv (deriv P.f) (a ξ)*(x ξ-a ξ)^2)| ≤ B*C*δ*|x ξ-a ξ|^2 by
      rw [abs_mul,abs_neg]
      linarith only [hj,h₅]) using 2
  unfold rem₁
  ring

end HeatSelection
