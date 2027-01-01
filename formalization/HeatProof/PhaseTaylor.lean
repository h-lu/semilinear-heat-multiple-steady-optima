module

public import HeatProof.PhaseDerivative

/-!
# A quantitative first order expansion, uniform on pairs near either well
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


variable {o : Spectral.Phase}

theorem difference_linear (hx : ‖x-o‖ ≤ r) (hy : ‖y-o‖ ≤ r) :
    ‖h.dynamics x-h.dynamics y-h.jacobian o (x-y)‖ ≤ h.curvatureBound*r*‖x-y‖ := by
  let S := Metric.closedBall o r
  have hd (z : Spectral.Phase) (_ : z ∈ S) :
      HasFDerivWithinAt (h.dynamics-⇑(h.jacobian o)) (h.jacobian z-h.jacobian o) S z :=
    ((h.dynamics_deriv z).sub (h.jacobian o).hasFDerivAt).hasFDerivWithinAt
  have hb (z : Spectral.Phase) (hz : z ∈ S) : ‖h.jacobian z-h.jacobian o‖ ≤
      h.curvatureBound*r := (h.jacobian_lip z o).trans (mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz) h.curvature_nn)
  have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (convex_closedBall _ _) (Metric.mem_closedBall.mpr (by rw [dist_eq_norm];exact hy) : y ∈ S)
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm];exact hx) : x ∈ S)
  rwa [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,← map_sub] at hh

def saddle (w : D.Well) (i : Bool) : Spectral.Phase := (w.location i,0)

def matrix (i : Bool) := h.jacobian (saddle w i)

theorem approx (i : Bool) (x : Spectral.Phase) :
    ‖h.dynamics x-h.matrix i (x-saddle w i)‖ ≤ h.curvatureBound*‖x-saddle w i‖*‖x-saddle w i‖ := by
  have hh := h.difference_linear (o := saddle w i) (x := x) (y := saddle w i) le_rfl
    (by rw [sub_self,norm_zero];exact norm_nonneg _)
  rwa [show h.dynamics (saddle w i) = 0 from h.equilibrium i,sub_zero] at hh

end Datum.Bounds.Patch
end HeatSelection.Switch
