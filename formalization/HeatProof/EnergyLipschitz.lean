module

public import HeatProof.LinkedPeak

/-!
# Lipschitz estimates for the vector field and for energy at a stationary point
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u


theorem vector_lip (x y : Spectral.Phase) :
    ‖h.dynamics x-h.dynamics y‖ ≤ 2*‖x-y‖ := by
  have he : ‖nilpotent (x-y)‖ ≤ ‖x-y‖ := by
    rw [phase_nil,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact norm_snd_le (x-y)
  linarith only [u.difference x y,he,norm_le_norm_sub_add
    (h.dynamics x-h.dynamics y) (nilpotent (x-y)),
    mul_le_mul_of_nonneg_right u.small (norm_nonneg (x-y)),norm_nonneg (x-y)]

theorem vector_near (i : Bool) (x : Spectral.Phase) :
    ‖h.dynamics x‖ ≤ 2*‖x-(w.location i,0)‖ := by
  simpa only [h.equilibrium,sub_zero] using u.vector_lip x (w.location i,0)

theorem gradient_near (i : Bool) (x : Spectral.Phase) :
    ‖h.grad x‖ ≤ 12*D.inertia*‖x-(w.location i,0)‖ := by
  have hp := D.inertia_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [h.hamilton_eq,Real.norm_eq_abs,abs_mul,abs_of_pos (h.density_pos x)]
  apply le_trans (mul_le_mul (h.density_range x).2 (abs_sub _ _) (abs_nonneg _) (by positivity))
  rw [abs_mul,abs_mul]
  have hy := u.vector_near i x
  have h₁ := mul_le_mul ((norm_fst_le _).trans hy) (norm_snd_le y)
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul ((norm_snd_le _).trans hy) (norm_fst_le y)
    (norm_nonneg _) (by positivity)
  simp only [Real.norm_eq_abs] at h₁ h₂
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ 3*D.inertia)).trans_eq (by ring)

theorem cost_lip (hx : ‖x‖ ≤ h.extent) (hy : ‖y‖ ≤ h.extent) :
    |h.energy x-h.energy y| ≤ 12*D.inertia*h.extent*‖x-y‖ := by
  have hd : ∀ z ∈ Metric.closedBall (0:Spectral.Phase) h.extent,
      HasFDerivWithinAt h.energy (h.grad z) (Metric.closedBall 0 h.extent) z :=
    fun _ hz => (h.energy_deriv (mem_closedBall_zero_iff.mp hz)).hasFDerivWithinAt
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd ?_ (convex_closedBall _ _)
    (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  intro z hz
  have hh := u.gradient_near false z
  rw [show (w.location false,(0:ℝ)) = 0 from rfl,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
    (by have := D.inertia_pos;positivity))

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
