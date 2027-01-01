module

public import HeatProof.StretchGain

/-!
# Cancellation of the first variation after testing by the adjoint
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

theorem scale_pair_le (θ : ℝ) (a b : H g) :
    -θ * ⟪a,b⟫_ℝ ≤ θ^2 * ‖a‖^2 + ‖b‖^2 := by
  have h := real_inner_le_norm ((-θ) • a) b
  rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_neg] at h
  have hs := sq_nonneg (|θ| * ‖a‖ - ‖b‖)
  rw [sub_sq,mul_pow,sq_abs] at hs
  linarith only [h,hs,sq_nonneg (θ * ‖a‖),sq_nonneg ‖b‖]

theorem stretch_point (hp : Model P) (ht : TaylorBound P R L)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hd : 0 ≤ d) (hd' : d ≤ 2)
    {B J D E N V G H₀ : H g} (U : U g)
    (hc : BoundedBy c R) (hx : BoundedBy x R)
    (hj : Reaction P c J) (hb : Reaction P x B) (hD : BoundedBy D A)
    (hE : ∀ᵐ ξ ∂dx g, -E ξ - N ξ + deriv P.f (c ξ) * D ξ = source P c ξ)
    (hn : Dirichlet D N) (hg : Dirichlet (x-c) G)
    (hw : H₀ = (d-1) • V + d • (G - (B - J))) :
    ⟪D,H₀⟫_ℝ + ⟪E,x-c⟫_ℝ ≤ d * (running P c U - running P x U) +
      (d-1) * ⟪D,V⟫_ℝ + (P.β + 2*A*L + 1) * ‖x-c‖^2 + (d-1)^2 * ‖E‖^2 := by
  have he : ∀ᵐ ξ ∂dx g, (sourceField hp c+E+N) ξ = deriv P.f (c ξ) * D ξ := by
    filter_upwards [hE,sourceField_ae hp c,Lp.coeFn_add (sourceField hp c+E) N,
      Lp.coeFn_add (sourceField hp c) E] with ξ h₁ h₂ h₃ h₄
    rw [h₃,Pi.add_apply,h₄,Pi.add_apply,h₂,← h₁]
    ring
  have hq := (abs_le.mp (ht.pair hc hx hj hb hD he)).1
  rw [inner_add_left,inner_add_left] at hq
  have hr := hp.source_variation x c U
  have ho := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (observe_le (x-c)) 2)
    hp.beta_pos.le
  have hR : running P x U - running P c U + ⟪D,G⟫_ℝ - ⟪D,B-J⟫_ℝ + ⟪E,x-c⟫_ℝ ≤
      (P.β/2+A*L)*‖x-c‖^2 := by
    rw [hn.symm_inner hg]
    linarith only [hq,hr,ho]
  have hS := mul_le_mul_of_nonneg_right hd'
    (mul_nonneg (add_nonneg (half_pos hp.beta_pos).le (mul_nonneg ha hl)) (sq_nonneg ‖x-c‖))
  rw [hw,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right]
  linarith only [mul_le_mul_of_nonneg_left hR hd,hS,scale_pair_le (d-1) E (x-c)]

end HeatSelection
