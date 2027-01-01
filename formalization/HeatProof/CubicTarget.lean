module

public import HeatProof.WallProbes

/-!
# The even exterior target is a genuine smooth compactly supported function
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}

theorem Kernels.even (κ : Kernels) (R r β θ M η : ℝ) (ξ : Point) :
    κ.data R r β θ M η (-ξ) = κ.data R r β θ M η ξ := by
  simp only [data,map_neg,mirror_even]

theorem Kernels.smooth (κ : Kernels) (R r β θ M η : ℝ) :
    ContDiff ℝ ∞ (κ.data R r β θ M η) := by
  have h₁ := κ.low_spec.smooth_mirror 5 R η
  have h₂ := κ.high_spec.smooth_mirror 11 R η
  have h₃ : ContDiff ℝ ∞ axis.symm := axis.symm.toContinuousLinearEquiv.contDiff
  exact ((contDiff_const.mul (h₁.comp h₃)).add (contDiff_const.mul (h₂.comp h₃))).div_const _

theorem Kernels.test (κ : Kernels) (hr : 0 < r) (hη : 0 < η) (hd : 2*η < R-r)
    (β θ M : ℝ) : Test (annulus (segment r R)) (κ.data R r β θ M η) := by
  let F := κ.data R r β θ M η
  have hs : tsupport F ⊆ {ξ : Point | R-2*η ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R-η} := by
    apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro ξ hξ
    obtain ⟨x,rfl⟩ := axis.surjective ξ
    change κ.data R r β θ M η (axis x) ≠ 0 at hξ
    simp only [data,LinearIsometryEquiv.symm_apply_apply] at hξ
    change R-2*η ≤ ‖axis x‖ ∧ ‖axis x‖ ≤ R-η
    rw [norm_axis]
    by_cases h : mirror κ.fifth 5 R η x ≠ 0
    · exact κ.low_spec.mirror_support hr hη hd 5 h
    apply κ.high_spec.mirror_support hr hη hd 11
    intro e
    exact hξ (by simp [e,not_not.mp h])
  refine ⟨κ.smooth _ _ _ _ _ _,?_,?_⟩
  · apply (isCompact_closedBall (0:Point) (R-η)).of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hs hξ).2
  intro ξ hξ
  have h := hs hξ
  simp only [annulus,segment,domain,Set.mem_sdiff,Metric.mem_ball,Metric.mem_closedBall,
    dist_zero_right,not_le]
  exact ⟨by linarith only [h.2,hη],by linarith only [h.1,hd]⟩

theorem Kernels.model (κ : Kernels) (hg : Allowed (segment r R)) (hβ : 0 < β) (θ M η : ℝ) :
    Model (κ.problem R r β θ M η) := by
  refine ⟨hg,hβ,by change ContDiff ℝ 3 (fun t : ℝ => t^3);fun_prop,
    fun a b h => (Odd.strictMono_pow (by decide : Odd 3)).monotone h,by simp [problem,cubic],?_⟩
  have hc := (κ.smooth R r β θ M η).continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Point) R).exists_bound_of_continuousOn hc.continuousOn
  refine (memLp_top_of_bound (μ := dx (segment r R)) hc.aestronglyMeasurable C ?_).mono_measure
    (dz_le_dx (segment r R))
  filter_upwards [dx_ae (segment r R)] with ξ hξ
  exact hC _ (Metric.ball_subset_closedBall hξ)

end HeatSelection.Cubic
