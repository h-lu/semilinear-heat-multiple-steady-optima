module

public import HeatProof.ClockWindow

/-!
# Uniform speed bounds and local energy comparison on an orbit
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

abbrev Dial := Spectral.Phase →L[ℝ] ℝ

def position : Dial := ContinuousLinearMap.fst ℝ ℝ ℝ

def Measures (p : Dial) (B : ℝ) (x y : Spectral.Phase) : Prop :=
  ‖x-y‖ ≤ B*(|p x-p y|+|p (h.dynamics x)-p (h.dynamics y)|)

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u

theorem position_measures (x y : Spectral.Phase) : h.Measures position 2 x y := by
  have hh := u.speed_diff x.1 x.2 y.1 y.2
  rw [Prod.mk.eta,Prod.mk.eta] at hh
  have hd := hh.trans (mul_le_mul_of_nonneg_right u.small (le_max_of_le_left
    (abs_nonneg (x.1-y.1))))
  change max |x.1-y.1| |x.2-y.2| ≤ 2*(|x.1-y.1|+
    |(h.dynamics x).1-(h.dynamics y).1|)
  rcases le_total |x.1-y.1| |x.2-y.2| with he|he
  · rw [max_eq_right he] at hd ⊢
    linarith only [hd,abs_nonneg (x.1-y.1),abs_nonneg (x.2-y.2),abs_le.mp
      (abs_abs_sub_abs_le_abs_sub ((h.dynamics x).1-(h.dynamics y).1) (x.2-y.2))]
  rw [max_eq_left he]
  linarith only [abs_nonneg (x.1-y.1),abs_nonneg ((h.dynamics x).1-(h.dynamics y).1)]

theorem near_cost (i : Bool) (hx : ‖x‖ ≤ h.extent) (hy : ‖y‖ ≤ h.extent)
    (hl : ‖x-(w.location i,0)‖ ≤ r) (hk : ‖y-(w.location i,0)‖ ≤ r) :
    |h.energy x-h.energy y| ≤ 12*D.inertia*r*‖x-y‖ := by
  let S := Metric.closedBall (0:Spectral.Phase) h.extent ∩ Metric.closedBall (w.location i,0) r
  have hd : ∀ z ∈ S, HasFDerivWithinAt h.energy (h.grad z) S z :=
    fun _ hz => (h.energy_deriv (mem_closedBall_zero_iff.mp hz.1)).hasFDerivWithinAt
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd ?_
    ((convex_closedBall _ _).inter (convex_closedBall _ _))
    ⟨mem_closedBall_zero_iff.mpr hy,Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hk)⟩
    ⟨mem_closedBall_zero_iff.mpr hx,Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hl)⟩
  intro z hz
  exact (u.gradient_near i z).trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz.2)
    (by have := D.inertia_pos;positivity))

theorem motion_bound (hx : ‖x‖ ≤ h.extent) : ‖h.dynamics x‖ ≤ 1 := by
  have hh := u.vector_near false x
  rw [show (w.location false,(0:ℝ)) = 0 from rfl,sub_zero] at hh
  linarith only [hh,hx,h.extent_lt]

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
