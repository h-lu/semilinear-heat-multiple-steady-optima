module

public import HeatProof.WallChange

/-!
# Exact coefficient and sign of the target paired against a state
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

def Kernels.reward (κ : Kernels) (R η θ M : ℝ) (u : ℝ → ℝ) :=
  θ * κ.low R η u + M * κ.eleventh R η u

theorem Kernels.integral (κ : Kernels) (hr : 0 < r) (hβ : 0 < β)
    (hη : 0 < η) (hd : η ≤ R) (θ M : ℝ) (hu : ContinuousOn u (Icc (-R) R)) :
    2*r*β*(∫ x, κ.data R r β θ M η (axis x)*u x ∂dt (-R) R) = κ.reward R η θ M u := by
  have h₁ : Integrable (fun x => θ*20*(mirror κ.fifth 5 R η x*u x)) (dt (-R) R) :=
    (show Integrable (fun x => mirror κ.fifth 5 R η x*u x) (dt (-R) R)
      from (((κ.low_spec.smooth_mirror _ _ _).continuous.continuousOn.mul hu).integrableOn_Icc)).const_mul _
  have h₂ : Integrable (fun x => M*103950*(mirror κ.high 11 R η x*u x)) (dt (-R) R) :=
    (show Integrable (fun x => mirror κ.high 11 R η x*u x) (dt (-R) R)
      from (((κ.high_spec.smooth_mirror _ _ _).continuous.continuousOn.mul hu).integrableOn_Icc)).const_mul _
  simp only [data,LinearIsometryEquiv.symm_apply_apply,div_mul_eq_mul_div,integral_div,add_mul,
    mul_assoc (θ*20),mul_assoc (M*103950)]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,κ.low_spec.both_integral hη hd _ hu,
    κ.high_spec.both_integral hη hd _ hu,mul_div_cancel₀ _ (by positivity)]
  unfold reward low eleventh
  ring

theorem annulus_subset (r R : ℝ) : annulus (segment r R) ⊆ exterior (segment r R) :=
  fun _ hx => ⟨hx.1,fun h => hx.2 (Metric.ball_subset_closedBall h)⟩

theorem Kernels.source_zero (hp : Model (κ.problem R r β θ M η))
    (hη : 0 < η) (hd : 2*η < R-r) :
    read (sourceField hp 0) =ᵐ[dt (-R) R] (fun t => -β * κ.data R r β θ M η (axis t)) := by
  have ht := κ.test (r := r) hp.geometry.2.2.1 hη hd β θ M
  filter_upwards [(axis_domain_map r R).quasiMeasurePreserving.ae (sourceField_ae hp 0),
    (axis_domain_map r R).quasiMeasurePreserving.ae (Lp.coeFn_zero ℝ 2 (dx (segment r R)))]
    with t h h₀
  rw [read,h,source]
  by_cases he : axis t ∈ exterior (segment r R)
  · rw [indicator_of_mem he,residual,h₀,Pi.zero_apply,zero_sub,mul_neg,neg_mul]
    rfl
  rw [indicator_of_notMem he,mul_zero,ht.vanish (fun h => he (annulus_subset r R h)),mul_zero]

theorem Kernels.zero_pair (hp : Model (κ.problem R r β θ M η))
    (hη : 0 < η) (hd : 2*η < R-r) (hu : ContinuousOn u (Icc (-R) R))
    (hx : read X =ᵐ[dt (-R) R] u) :
    2*r*⟪sourceField hp 0,X⟫_ℝ = -κ.reward R η θ M u := by
  have hr : 0 < r := hp.geometry.2.2.1
  have hh := integral_congr_ae ((source_zero hp hη hd).mul hx)
  simp only [Pi.mul_apply] at hh
  rw [read_inner,hh]
  simp only [mul_assoc (-β),integral_const_mul]
  rw [← κ.integral hr (show 0 < β from hp.beta_pos) hη (by linarith) θ M hu]
  change 2*r*(-β * _) = -(2*r*β * _)
  ring

end HeatSelection.Cubic
