module

public import HeatProof.SharedHistory

/-!
# Bounds for differences of the two sources along bounded solutions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

theorem Model.reaction_lipschitz (hp : Model P) (R : ℝ) :
    ∃ C : ℝ, ∀ ⦃x c F J : H g⦄, BoundedBy x R → BoundedBy c R →
      Reaction P x F → Reaction P c J → ‖F-J‖ ≤ C*‖x-c‖ := by
  obtain ⟨C,hC⟩ := hp.smooth.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  refine ⟨C,?_⟩
  intro x c F J hx hc hf hj
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hx,hc,hf,hj,Lp.coeFn_sub x c,Lp.coeFn_sub F J] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₅,h₆,Pi.sub_apply,h₃,h₄,← dist_eq_norm]
  exact hC.dist_le_mul _ (abs_le.mp h₁) _ (abs_le.mp h₂)

theorem Model.adjoint_lipschitz (hp : Model P) (R A : ℝ) :
    ∃ C K : ℝ, ∀ ⦃x c b p v w l h : H g⦄,
      BoundedBy x R → BoundedBy c R → BoundedBy b A →
      (∀ᵐ ξ ∂dx g, -v ξ - l ξ + deriv P.f (x ξ) * p ξ = source P x ξ) →
      (∀ᵐ ξ ∂dx g, -w ξ - h ξ + deriv P.f (c ξ) * b ξ = source P c ξ) →
      ‖-(v-w)-(l-h)‖^2 ≤ 2*(C^2*‖x-c‖^2+K^2*‖p-b‖^2) := by
  have hs : ContDiff ℝ 2 (deriv P.f) := hp.smooth.deriv' (n := 2)
  obtain ⟨L,hL⟩ := hs.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  let C := P.β + L*A
  refine ⟨C,K,?_⟩
  intro x c b p v w l h hx hc hb he he'
  rw [norm_sq_L2,norm_sq_L2,norm_sq_L2,← integral_const_mul,← integral_const_mul,
    ← integral_add ((norm_sq_integrable (Lp.memLp (x-c))).const_mul _)
      ((norm_sq_integrable (Lp.memLp (p-b))).const_mul _),← integral_const_mul]
  refine integral_mono_ae (norm_sq_integrable (Lp.memLp _))
    ((((norm_sq_integrable (Lp.memLp (x-c))).const_mul _).add
      ((norm_sq_integrable (Lp.memLp (p-b))).const_mul _)).const_mul _) ?_
  filter_upwards [hx,hc,hb,he,he',Lp.coeFn_sub x c,Lp.coeFn_sub p b,
    Lp.coeFn_sub (-(v-w)) (l-h),Lp.coeFn_neg (v-w),Lp.coeFn_sub v w,Lp.coeFn_sub l h]
    with ξ hx hc hb he he' h₁ h₂ h₃ h₄ h₅ h₆
  have h₇ := hL.dist_le_mul _ (abs_le.mp hx) _ (abs_le.mp hc)
  rw [Real.dist_eq,Real.dist_eq] at h₇
  have h₈ := Q.bounds (x ξ)
  rw [hQ _ hx] at h₈
  have h₉ : |(exterior g).indicator (fun _ => P.β) ξ| ≤ P.β := by
    by_cases hi : ξ ∈ exterior g <;> simp [hi,abs_of_pos hp.beta_pos,hp.beta_pos.le]
  have hj : |-(v ξ-w ξ)-(l ξ-h ξ)| ≤ C * |x ξ-c ξ| + K * |p ξ-b ξ| := by
    rw [show -(v ξ-w ξ)-(l ξ-h ξ) =
        ((source P x ξ - source P c ξ) - (deriv P.f (x ξ)-deriv P.f (c ξ))*b ξ) -
        deriv P.f (x ξ)*(p ξ-b ξ) by linarith only [he,he'],source_diff]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_right h₉ (abs_nonneg _))
        (mul_le_mul h₇ hb (abs_nonneg _) (mul_nonneg L.coe_nonneg (abs_nonneg _)))).trans_eq ?_
      unfold C
      ring
    rw [abs_mul,abs_of_nonneg h₈.1]
    exact mul_le_mul_of_nonneg_right h₈.2 (abs_nonneg _)
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,Pi.sub_apply,Pi.neg_apply,Real.norm_eq_abs]
  simpa only [mul_pow,mul_add] using (pow_le_pow_left₀ (abs_nonneg _) hj 2).trans add_sq_le

end HeatSelection
