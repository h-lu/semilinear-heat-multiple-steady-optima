module

public import HeatProof.CappedProduct

/-!
# Linearization of the capped adjoint coupling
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

namespace Local
variable {a b c x y r L K A M : ℝ}

variable {u v h k : H g} {X Y Z : E g} {R B : ℝ}


abbrev Row (g : Geometry) := E g →L[ℝ] H g
def left (g : Geometry) : Row g := ContinuousLinearMap.fst _ _ _
def right (g : Geometry) : Row g := ContinuousLinearMap.snd _ _ _

def prodGrad (X : E g) : Row g :=
  (capOp X.2).comp ((tangent.op X.1).comp (left g)) +
    (multSlope X.1).comp ((capped.op X.2).comp (right g))

theorem grad_eq (X Z : E g) : prodGrad X Z =
    capOp X.2 (tangent.op X.1 Z.1)+multSlope X.1 (capped.op X.2 Z.2) := rfl

theorem grad_size (X Z : E g) : ‖prodGrad X Z‖ ≤ 3*‖Z‖ := by
  rw [grad_eq]
  apply (norm_add_le _ _).trans
  have h₁ := (cap_size X.2 _).trans (mul_le_mul_of_nonneg_left
    (tangent.size X.1 Z.1) two_pos.le)
  have h₂ := (multSlope_norm X.1 _).trans (capped.size X.2 Z.2)
  linarith only [h₁,h₂,fst_le Z,snd_le Z]

theorem grad_first (hb : PairBound (X-Y) R) (hR : 0 ≤ R) (h : H g) :
    ‖capOp X.2 (tangent.op X.1 h)-capOp Y.2 (tangent.op Y.1 h)‖ ≤ 7*R*‖h‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (capOp X.2 (tangent.op Y.1 h)) _).trans
  rw [← map_sub]
  have h₁ := (cap_size X.2 _).trans (mul_le_mul_of_nonneg_left
    (tangent.op_change (u := X.1) (v := Y.1) hb.1 h) two_pos.le)
  have h₂ := (cap_change (v := X.2) (u := Y.2) hb.2 _).trans
    (mul_le_mul_of_nonneg_left (tangent.size Y.1 h) hR)
  linarith only [h₁,h₂]

theorem grad_second (hb : PairBound (X-Y) R) (hR : 0 ≤ R) (h : H g) :
    ‖multSlope X.1 (capped.op X.2 h)-multSlope Y.1 (capped.op Y.2 h)‖ ≤ 2*R*‖h‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (multSlope X.1 (capped.op Y.2 h)) _).trans
  rw [← map_sub]
  have h₁ := (multSlope_norm X.1 _).trans (capped.op_change (u := X.2) (v := Y.2) hb.2 h)
  have h₂ := (slope_change (v := X.1) (u := Y.1) hb.1 _).trans
    (mul_le_mul_of_nonneg_left (capped.size Y.2 h) hR)
  linarith only [h₁,h₂]

theorem grad_change (hb : PairBound (X-Y) R) (hR : 0 ≤ R) (Z : E g) :
    ‖prodGrad X Z-prodGrad Y Z‖ ≤ 9*R*‖Z‖ := by
  rw [grad_eq,grad_eq,add_sub_add_comm]
  apply (norm_add_le _ _).trans
  linarith only [grad_first hb hR Z.1,grad_second hb hR Z.2,
    mul_le_mul_of_nonneg_left (fst_le Z) hR,mul_le_mul_of_nonneg_left (snd_le Z) hR]

end Local
end HeatSelection.Switch
