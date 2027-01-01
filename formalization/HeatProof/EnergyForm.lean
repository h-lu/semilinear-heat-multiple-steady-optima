module

public import HeatProof.PhaseForm

/-!
# Quadratic error for the energy gradient near a stationary position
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


def formError := 4*h.densityModulus+6*D.inertia*h.curvatureBound

theorem formError_nn : 0 ≤ h.formError := by
  have := h.densityModulus_nn
  have := h.curvature_nn
  have := D.inertia_pos
  unfold formError
  positivity

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u

theorem grad_error (i : Bool) (x y : Spectral.Phase) :
    |h.grad x y-h.density (saddle w i)*wedge (h.matrix i (x-saddle w i)) y| ≤
      h.formError*‖x-saddle w i‖^2*‖y‖ := by
  let z := saddle w i
  have hf : ‖h.dynamics x‖ ≤ 2*‖x-z‖ := u.vector_near i x
  have hd := (wedge_bound (h.dynamics x) y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf two_pos.le) (norm_nonneg _))
  have hh : h.grad x y-h.density z*wedge (h.matrix i (x-z)) y =
      (h.density x-h.density z)*wedge (h.dynamics x) y+
        h.density z*(wedge (h.dynamics x) y-wedge (h.matrix i (x-z)) y) := by
    rw [h.hamilton_eq];unfold wedge;ring
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (h.density_pos z)]
  have hi := mul_le_mul (h.density_lip x z) hd (abs_nonneg _)
    (mul_nonneg h.densityModulus_nn (norm_nonneg _))
  have hj := mul_le_mul (h.density_range z).2 (h.wedge_error i x y)
    (abs_nonneg _) (by have := D.inertia_pos;positivity)
  exact (add_le_add hi hj).trans_eq (by unfold formError z;ring)

theorem along_line (i : Bool) (x : Spectral.Phase) (hs : s ∈ Icc (0:ℝ) 1) :
    |h.grad (saddle w i+s • x) x-s*(h.density (saddle w i)*wedge (h.matrix i x) x)| ≤
      h.formError*‖x‖^3 := by
  have hh := u.grad_error i (saddle w i+s • x) x
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1] at hh
  have he : wedge (s • h.matrix i x) x = s*wedge (h.matrix i x) x := by
    change s*(h.matrix i x).1*x.2-s*(h.matrix i x).2*x.1 = _
    unfold wedge
    ring
  rw [he,mul_left_comm (h.density _) s] at hh
  apply hh.trans
  rw [show ‖x‖^3 = ‖x‖^2*‖x‖ from pow_succ _ _,← mul_assoc _ (‖x‖^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hs.1 (norm_nonneg x))
      (mul_le_of_le_one_left (norm_nonneg x) hs.2) 2) h.formError_nn) (norm_nonneg x)

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
