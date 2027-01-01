module

public import HeatProof.EnergyTaylor

/-!
# Conversion from energy to squared speeds relative to the true poles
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


def normalization (i : Bool) := 2*h.velocity i vertical/h.density (saddle w i)

def quadratic (i : Bool) (y : Spectral.Phase) := (h.velocity i y)^2-(w.rate i)^2*y.1^2

theorem normalization_eq (i : Bool) (x : Spectral.Phase) :
    h.normalization i*(h.density (saddle w i)*wedge (h.matrix i x) x/2) =
      h.quadratic i x := by
  have hp := h.density_pos (saddle w i)
  rw [normalization,quadratic,← h.form_eq]
  field_simp

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u

theorem norm_pos (i : Bool) : 0 < h.normalization i :=
  div_pos (mul_pos two_pos ((by norm_num : (0:ℝ) < 1/2).trans_le (u.dial_positive i)))
    (h.density_pos _)

theorem quadratic_error (i : Bool) (hx : ‖x‖ ≤ h.extent) :
    |h.quadratic i (x-saddle w i)-h.normalization i*h.energy x| ≤
      h.normalization i*h.formError*‖x-saddle w i‖^3 := by
  rw [← h.normalization_eq,← mul_sub,abs_mul,abs_of_pos (u.norm_pos _),abs_sub_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u.energy_taylor i hx) (u.norm_pos i).le

theorem matrix_bound (i : Bool) : ‖h.matrix i‖ ≤ 2 := by
  apply (h.dynamics_deriv (saddle w i)).le_of_lip' two_pos.le
  exact Eventually.of_forall fun y => u.vector_lip _ _

theorem velocity_bound (i : Bool) (x : Spectral.Phase) : |h.velocity i x| ≤ 2*‖x‖ :=
  (norm_fst_le _).trans (((h.matrix i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (u.matrix_bound i) (norm_nonneg x)))

theorem velocity_norm (i : Bool) : ‖h.velocity i‖ ≤ 2 :=
  (h.velocity i).opNorm_le_bound two_pos.le (u.velocity_bound i)

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
