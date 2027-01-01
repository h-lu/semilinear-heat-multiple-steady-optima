module

public import HeatProof.SpaceEstimate

/-!
# Spatial coercivity away from the observed zero set
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman

variable {φ ψ w f d a b k : Space g → ℝ} {α τ : ℝ} {x : Space g} {i : Fin g.n}

theorem spatial_full (hg : Allowed g) (hα : 0 < α) (hτ : 0 ≤ τ)
    {y h : H g} (hd : Dirichlet y h) (v : H g) :
    let Y := W g α τ y
    τ*⟪Y,V g α τ Y⟫_ℝ - 2*⟪W g α τ v,A hg α τ h + τ^2 • D g α Y⟫_ℝ ≤
      ‖output g α τ Y v h‖^2 := by
  refine dirichlet_induction (Q := fun y h =>
    let Y := W g α τ y
    τ*⟪Y,V g α τ Y⟫_ℝ - 2*⟪W g α τ v,A hg α τ h + τ^2 • D g α Y⟫_ℝ ≤
      ‖output g α τ Y v h‖^2) hg (fun _ h => spatial_smooth hg hα hτ h v) ?_ hd
  intro Y H y h hh hy hz
  have hw := ((W g α τ).continuous.tendsto _).comp hy
  have hv := ((V g α τ).continuous.tendsto _).comp hw
  have ha := ((A hg α τ).continuous.tendsto _).comp hz
  have hd := ((D g α).continuous.tendsto _).comp hw
  have hk := ((K g α).continuous.tendsto _).comp hw
  have ho := ((W g α τ).continuous.tendsto _).comp ((tendsto_const_nhds (x := v)).sub hz)
  exact le_of_tendsto_of_tendsto' (((hw.inner hv).const_mul τ).sub
    (((tendsto_const_nhds (x := W g α τ v)).inner (ha.add (hd.const_smul (τ^2)))).const_mul 2))
    ((ho.add (hk.const_smul (3*τ))).norm.pow 2) hh

theorem gain_pos (hα : 0 < α) (hr : 2 ≤ α*g.r^2) (hg : Allowed g) (hx : x ∉ actuator g) :
    0 < gain α x := by
  have h : g.r ≤ ‖x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
  have h₁ := hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.2.2.1.le h 2) hα.le)
  have h₂ : 0 < 8*α*‖x‖^2 - 10 := by linarith
  have h₃ := hg.2.2.1.trans_le h
  have h₄ := slope_pos hα x
  unfold gain speed
  simp only [Pi.mul_apply,radiusSq]
  positivity

theorem gain_bound (hg : Allowed g) :
    ∃ α c M : ℝ, 0 < α ∧ 0 < c ∧ 0 ≤ M ∧ ∀ τ : ℝ, ∀ᵐ ξ ∂dx g,
      ξ ∉ actuator g → c*τ^2 - M ≤ coeffV α τ ξ := by
  let α := 2/g.r^2
  have hr := hg.2.2.1
  have ha : 0 < α := by unfold α;positivity
  have he : 2 ≤ α*g.r^2 := (div_le_iff₀ (sq_pos_of_pos hr)).mp le_rfl
  let S := Metric.closedBall (0 : Space g) g.R \ actuator g
  have hc : IsCompact S := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hmin : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c ≤ gain α x := by
    rcases S.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨x,hx,h'⟩ := hc.exists_isMinOn h (gain_cont g α).continuousOn
    exact ⟨_,gain_pos ha he hg hx.2,fun _ h => h' h⟩
  obtain ⟨c,hc,hc'⟩ := hmin
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Space g) g.R).exists_bound_of_continuousOn
    (lap_smooth (shift_smooth g α)).continuous.continuousOn
  refine ⟨α,c,|M|,ha,hc,abs_nonneg _,fun τ => ?_⟩
  filter_upwards [dx_ae g] with ξ hx
  intro hn
  have hb := Metric.ball_subset_closedBall hx
  rw [coeffV,mul_comm c]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (hc' _ ⟨hb,hn⟩) (sq_nonneg _))
    ((le_abs_self _).trans ((hM _ hb).trans (le_abs_self _)))

end Carleman
end HeatSelection
