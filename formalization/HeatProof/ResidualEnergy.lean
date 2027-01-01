module

public import HeatProof.SheetResidual

/-!
# Energy error at the projection of a near equilibrium
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}

namespace Valid
variable {p} (h : p.Valid d a δ) {x y u v : Spectral.Phase}


def errorFactor (d : Decay D) (δ : ℝ) :=
  (4+4*d.coeff δ*‖coords D‖)*(2*d.coeff δ)

theorem errorFactor_pos (d : Decay D) (hδ : 0 < δ) : 0 < errorFactor d δ := by
  have hp := one_pos.trans_le (d.coeff_large hδ)
  unfold errorFactor
  positivity

theorem residual_energy {R : E g} (he : p.Dynamics X R)
    (hx : PairBound X a) (hy : PairBound (h.sheet.lift (coords D X)) a) :
    |h.energy (coords D X)-p.hamilton X R| ≤ errorFactor d δ*‖R‖^2 := by
  have hu : Graph D.ref X (R-h.sheet.field X) := by rw [h.agree hx];exact he
  have hh := h.trapezoid hx hy he (h.dynamics hy)
  let Y := h.sheet.lift (coords D X)
  let U := h.jet.vector (coords D X)
  have hi := h.sheet.defect_lift hu
  have hj := h.jet.vector_residual hu
  have hs : |symp (R+U) (Y-X)/2| ≤ (‖R‖+‖U‖)*‖Y-X‖ := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos),div_le_iff₀ two_pos]
    linarith only [symp_norm (R+U) (Y-X),
      mul_le_mul_of_nonneg_right (norm_add_le R U) (norm_nonneg (Y-X))]
  have hk : 3*p.L a*‖Y-X‖ ≤ 3*‖R‖ := by
    have h₁ := mul_le_mul_of_nonneg_left hi (h.sheet.nonneg)
    linarith only [h₁,mul_le_mul_of_nonneg_right h.small (norm_nonneg R)]
  unfold energy
  apply (abs_sub_le _ (p.hamilton X R+symp (R+U) (Y-X)/2) _).trans
  rw [← sub_sub,add_sub_cancel_left]
  apply (add_le_add hh hs).trans
  change 3*p.L a*‖Y-X‖^2+(‖R‖+‖U‖)*‖Y-X‖ ≤ _
  rw [sq,← mul_assoc,← add_mul]
  have hp := one_pos.trans_le (d.coeff_large h.pos)
  apply (mul_le_mul (add_le_add hk (add_le_add_right hj ‖R‖)) hi (norm_nonneg _) (by positivity)).trans
  unfold errorFactor
  exact le_of_eq (by ring)

end Valid

end Datum.Params
end HeatSelection.Switch
