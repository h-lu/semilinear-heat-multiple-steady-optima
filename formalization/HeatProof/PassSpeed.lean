module

public import HeatProof.EnergyScale

/-!
# Cubic error for crossing speed and turning speed squared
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


def passWeight (i : Bool) := h.normalization i/(w.rate i)^2

def passError (i : Bool) := 4*h.curvatureBound+h.normalization i*h.formError

def bendError := h.turnError*(4+(w.rate false)^2)+(w.rate false)^2*
  (h.normalization false*h.formError)

theorem square_diff {x y N C B : ℝ} (hx : |x-y| ≤ C*N*N) (hy : |x+y| ≤ B*N) :
    |x^2-y^2| ≤ C*B*N^3 := by
  rw [sq_sub_sq,abs_mul,mul_comm]
  apply (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq
  ring

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u

theorem pass_pos (i : Bool) : 0 < h.passWeight i :=
  div_pos (u.norm_pos _) (sq_pos_of_pos (h.roots i).1.pos)

theorem pass_nn (i : Bool) : 0 ≤ h.passError i := by
  have := u.norm_pos i
  have := h.curvature_nn
  have := h.formError_nn
  unfold passError
  positivity

theorem bend_nn : 0 ≤ h.bendError := by
  have := u.norm_pos false
  have := h.turnError_nn
  have := h.formError_nn
  unfold bendError
  positivity

theorem pass_residual (i : Bool) (hx : ‖x‖ ≤ h.extent) :
    |(h.dynamics x).1^2-(w.rate i)^2*((x.1-w.location i)^2+h.passWeight i*h.energy x)| ≤
      h.passError i*‖x-saddle w i‖^3 := by
  let z := x-saddle w i
  have hh : |(h.dynamics x).1-h.velocity i z| ≤ h.curvatureBound*‖z‖*‖z‖ :=
    (norm_fst_le _).trans (h.approx i x)
  have hj : |(h.dynamics x).1+h.velocity i z| ≤ 4*‖z‖ := by
    have hb : |(h.dynamics x).1| ≤ 2*‖z‖ := (norm_fst_le _).trans (u.vector_near i x)
    linarith only [abs_add_le (h.dynamics x).1 (h.velocity i z),hb,u.velocity_bound i z]
  have hp : (w.rate i)^2*h.passWeight i = h.normalization i :=
    mul_div_cancel₀ _ (sq_pos_of_pos (h.roots i).1.pos).ne'
  have he := u.quadratic_error i hx
  change |(h.velocity i z)^2-(w.rate i)^2*(x.1-w.location i)^2-h.normalization i*h.energy x| ≤ _ at he
  rw [mul_add,← mul_assoc ((w.rate i)^2),hp,passError]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp he,abs_le.mp (square_diff hh hj),
    show ‖z‖ = ‖x-saddle w i‖ from rfl]

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
