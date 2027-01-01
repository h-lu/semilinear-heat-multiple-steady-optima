module

public import HeatProof.LocalMass

/-!
# Source bounds in the two equations for deviations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}

/-- Pointwise squared H norm of both sources relative to the two free heat operators. -/
def PairForces (s T : ℝ) (x p v q h l : Path g) (L : ℝ) :=
  ∀ᵐ t ∂dt s T, pairSq (v t-h t) (-q t-l t) ≤ L * pairSq (x t) (p t)

theorem smallResidual.forces (hr : smallResidual hg D 0 μ s T x p v q h l) :
    PairForces s T x p v q h l (2*μ^2+4*(‖D.Q‖^2+‖D.M‖^2+1)) := by
  filter_upwards [hr] with t ht
  let X := x t
  let Y := p t
  let R := v t-h t
  let S := -q t-l t
  have h₁ : pairSq (R + D.Q X + feedbackMap hg Y) (S + D.Q Y - D.M X) ≤
      μ^2*pairSq X Y := by
    simpa only [R,S,X,Y,forwardR,backwardR,neg_zero,zero_smul,zero_add,zero_sub,sub_eq_add_neg] using! ht
  have h₂ := sub_norm_sq (R + D.Q X + feedbackMap hg Y) (D.Q X + feedbackMap hg Y)
  have h₃ := sub_norm_sq (S + D.Q Y - D.M X) (D.Q Y - D.M X)
  rw [add_assoc,add_sub_cancel_right] at h₂
  rw [add_sub_assoc,add_sub_cancel_right] at h₃
  have h₄ (L : H g →L[ℝ] H g) (z : H g) : ‖L z‖^2 ≤ ‖L‖^2 * ‖z‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _
  have h₅ := pow_le_pow_left₀ (norm_nonneg _) (feedbackMap_bound hg Y) 2
  rw [add_assoc R,add_sub_assoc S] at h₁
  change pairSq R S ≤ _ * pairSq X Y
  unfold pairSq at *
  linarith only [h₁,h₂,h₃,add_norm_sq (D.Q X) (feedbackMap hg Y),sub_norm_sq (D.Q Y) (D.M X),
    h₄ D.Q X,h₄ D.Q Y,h₄ D.M X,h₅,sq_nonneg ‖X‖,mul_nonneg (sq_nonneg ‖D.M‖) (sq_nonneg ‖Y‖)]

theorem Derivatives.sq_change (hx : Derivatives s T x v h) (ht : s ≤ T) :
    ‖x T‖^2-‖x s‖^2 = ∫ r, 2 * ⟪x r,v r⟫_ℝ ∂dt s T := by
  have he := hx.primitive.inner_integral hx.primitive ht
  simp only [real_inner_comm (x _),real_inner_self_eq_norm_sq,← two_mul] at he
  exact he.symm

theorem heat_pairing (hg : Allowed g) {X V H₀ : H g} (hd : Dirichlet X H₀) :
    2 * ⟪X,V⟫_ℝ ≤ ‖X‖^2 + ‖V-H₀‖^2 := by
  have hh := sq_nonneg ‖X - (V-H₀)‖
  rw [norm_sub_sq_real,inner_sub_right] at hh
  linarith only [hh,hd.energy hg,mul_nonneg (gap_pos hg).le (sq_nonneg ‖X‖)]

end HeatSelection
