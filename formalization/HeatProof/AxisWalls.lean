module

public import HeatProof.WallFloor

/-!
# Two-sided boundary estimates for the principal pair
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable (D : Datum g)


def ceiling := 1 + smoothSize g ‖D.P‖ ‖D.P-D.threshold • D.mulN D.Y‖

theorem P_sup : BoundedBy D.P D.ceiling :=
  (D.P_graph.bounded D.hg).mono (le_add_of_nonneg_left zero_le_one)

theorem ceiling_pos : 0 < D.ceiling := by
  have hp := nashFactor_pos g
  unfold ceiling smoothSize
  positivity

theorem weight_bound : ∃ C : ℝ, 0 < C ∧ ∀ᵐ ξ ∂dx g, |D.N ξ| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space g) g.R).exists_bound_of_continuousOn
    D.test.1.continuous.continuousOn
  refine ⟨max 1 C,lt_max_of_lt_left one_pos,?_⟩
  filter_upwards [dx_ae g] with ξ hm using
    (hC ξ (Metric.ball_subset_closedBall hm)).trans (le_max_right _ _)

theorem actuator_field (hg : Allowed g) (x : H g) :
    ∀ᵐ ξ ∂dx g, inject hg (cut (du_le_dx hg) x) ξ = (actuator g).indicator x ξ := by
  apply (inject_ae hg _).trans
  exact (ae_eq_restrict_iff_indicator_ae_eq (actuator_measurable g)).mp
    (by rw [actuator_restrict hg];exact cut_ae _ _)

theorem Y_rhs :
    ∀ᵐ ξ ∂dx g, inject D.hg D.first ξ = (actuator g).indicator D.P ξ := by
  rw [← D.P_control]
  exact actuator_field D.hg _

theorem lower_Y : ∃ c : ℝ, 0 < c ∧ ∀ᵐ ξ ∂dx g, c * wall g ξ ≤ D.Y ξ := by
  apply wall_floor D.hg D.Y_graph
  · filter_upwards [D.Y_rhs,D.P_pos] with ξ he hp
    rw [he]
    by_cases h : ξ ∈ actuator g
    · rw [indicator_of_mem h];exact hp.le
    rw [indicator_of_notMem h]
  intro he
  have hh := D.Y_unit
  simp [he,moment] at hh

theorem lower_P : ∃ c : ℝ, 0 < c ∧ ∀ᵐ ξ ∂dx g, c * wall g ξ ≤ D.P ξ := by
  refine wall_floor D.hg D.P_graph ?_ D.P_ne
  filter_upwards [Lp.coeFn_smul D.threshold (D.mulN D.Y),D.mulN_ae D.Y,D.Y_pos]
    with ξ ha hb hp
  rw [ha,Pi.smul_apply,smul_eq_mul,hb]
  exact mul_nonneg D.threshold_pos.le (mul_nonneg (D.pos _) hp.le)

theorem upper_Y : WallBound D.Y D.ceiling := by
  refine wall_bound D.hg D.Y_graph D.ceiling_pos.le ?_
  filter_upwards [D.Y_rhs,D.P_sup] with ξ he hp
  rw [he]
  by_cases h : ξ ∈ actuator g
  · rwa [indicator_of_mem h]
  rw [indicator_of_notMem h,abs_zero];exact D.ceiling_pos.le

theorem upper_P : ∃ C : ℝ, 0 < C ∧ WallBound D.P C := by
  obtain ⟨C,hC,h⟩ := D.weight_bound
  have hh := mul_pos D.threshold_pos (mul_pos hC (size_pos D.hg))
  refine ⟨_,hh,wall_bound D.hg D.P_graph hh.le ?_⟩
  filter_upwards [Lp.coeFn_smul D.threshold (D.mulN D.Y),D.mulN_ae D.Y,h,D.Y_bounded]
    with ξ ha hb h₁ h₂
  rw [ha,Pi.smul_apply,smul_eq_mul,hb,abs_mul,abs_of_pos D.threshold_pos,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) hC.le) D.threshold_pos.le

end Datum
end HeatSelection.Switch
