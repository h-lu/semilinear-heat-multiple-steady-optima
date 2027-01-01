module

public import HeatProof.ResponseOrder

/-!
# Strict comparison of the reference adjoint source on the support of the bump
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable (D : Datum g) {x y : H g} {s r t c a b : ℝ} {X : ℝ → E g} {R : Path g}


theorem inside_mono (h : x ≤ y) : inside D.hg x ≤ inside D.hg y := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [inside_ae D.hg x,inside_ae D.hg y,(Lp.coeFn_le _ _).mpr h]
    with ξ ha hb he
  rw [ha,hb]
  by_cases hi : ξ ∈ actuator g
  · rwa [indicator_of_mem hi,one_mul,one_mul]
  simp [indicator_of_notMem hi]

theorem Y_inside : Dirichlet D.Y (D.Y-inside D.hg D.P) := by
  change Dirichlet D.Y (D.Y-inject D.hg (cut (du_le_dx D.hg) D.P))
  rw [D.P_control]
  exact D.Y_graph

theorem on_bump : ∃ a : ℝ, 0 < a ∧ ∀ᵐ ξ ∂dx g, D.N ξ ≠ 0 → a ≤ D.Y ξ := by
  have hn : (tsupport D.N).Nonempty := by
    by_contra h
    apply D.nz
    ext ξ
    by_contra he
    exact h ⟨ξ,subset_closure (show ξ ∈ Function.support D.N from he)⟩
  have hc : IsCompact (tsupport D.N) := D.test.2.1
  obtain ⟨ξ,hξ,hl⟩ := hc.exists_isMinOn hn (wall_smooth g).continuous.continuousOn
  obtain ⟨a,ha,hh⟩ := D.lower_Y
  refine ⟨_,mul_pos ha ((wall_pos D.hg).mpr (D.test.2.2 hξ).1),?_⟩
  filter_upwards [hh] with ζ hζ he
  exact (mul_le_mul_of_nonneg_left (hl (subset_closure
    (show ζ ∈ Function.support D.N from he))) ha.le).trans hζ

def feedback (x : H g) := D.threshold • D.mulN (Slope x)

theorem feedback_ae (x : H g) :
    ∀ᵐ ξ ∂dx g, D.feedback x ξ = D.threshold*D.N ξ*slope (x ξ) := by
  filter_upwards [Lp.coeFn_smul D.threshold (D.mulN (Slope x)),D.mulN_ae (Slope x),Slope_ae x]
    with ξ ha hb hc
  rw [feedback,ha,Pi.smul_apply,smul_eq_mul,hb,hc,mul_assoc]

theorem feedback_neg (x : H g) : D.feedback (-x) = -D.feedback x := by
  apply Lp.ext
  filter_upwards [D.feedback_ae (-x),D.feedback_ae x,Lp.coeFn_neg x,Lp.coeFn_neg (D.feedback x)]
    with ξ ha hb hc hd
  simp only [ha,hd,hb,hc,Pi.neg_apply,slope,root,neg_sq,neg_div,mul_neg]

theorem slope_mono : Monotone slope := by
  apply monotone_of_deriv_nonneg (fun x => (slope_deriv x).differentiableAt)
  intro x
  rw [(slope_deriv x).deriv,bend]
  exact div_nonneg zero_le_one (pow_nonneg (root_pos x).le _)

theorem feedback_floor (c : ℝ) (h : ∀ᵐ ξ ∂dx g, D.N ξ ≠ 0 → -c * D.Y ξ ≤ slope (x ξ)) :
    -c • (D.threshold • D.mulN D.Y) ≤ D.feedback x := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [D.feedback_ae x,D.mulN_ae D.Y,Lp.coeFn_smul D.threshold (D.mulN D.Y),
    Lp.coeFn_smul (-c) (D.threshold • D.mulN D.Y),h] with ξ ha hb hc hd he
  rw [ha,hd,Pi.smul_apply,smul_eq_mul,hc,Pi.smul_apply,smul_eq_mul,hb]
  by_cases hn : D.N ξ = 0
  · simp [hn]
  linarith only [mul_le_mul_of_nonneg_left (he hn)
    (mul_nonneg D.threshold_pos.le (D.pos ξ))]

theorem initial_floor : ∃ c : ℝ, 0 < c ∧ ∀ x, -c • (D.threshold • D.mulN D.Y) ≤ D.feedback x := by
  obtain ⟨a,ha,hh⟩ := D.on_bump
  refine ⟨a⁻¹,inv_pos.mpr ha,fun x => D.feedback_floor _ ?_⟩
  filter_upwards [hh] with ξ hξ he
  apply le_trans _ (abs_le.mp (slope_bound (x ξ))).1
  rw [neg_mul,neg_le_neg_iff]
  exact one_le_inv_mul₀ ha |>.mpr (hξ he)

end Datum
end HeatSelection.Switch
