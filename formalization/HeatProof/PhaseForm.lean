module

public import HeatProof.DensityModulus

/-!
# The quadratic form determined by the two exponential rates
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


def wedge (x y : Spectral.Phase) : ℝ := x.1*y.2-x.2*y.1

theorem wedge_bound (x y : Spectral.Phase) : |wedge x y| ≤ 2*‖x‖*‖y‖ := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have hj : |x.1| * |y.2| ≤ ‖x‖*‖y‖ :=
    mul_le_mul (norm_fst_le x) (norm_snd_le y) (abs_nonneg _) (norm_nonneg _)
  have hk : |x.2| * |y.1| ≤ ‖x‖*‖y‖ :=
    mul_le_mul (norm_snd_le x) (norm_fst_le y) (abs_nonneg _) (norm_nonneg _)
  linarith only [hj,hk]

theorem form_eq (i : Bool) (x : Spectral.Phase) :
    h.velocity i vertical * wedge (h.matrix i x) x =
      h.velocity i x ^ 2 - (w.rate i)^2*x.1^2 := by
  have ht := h.second_row i x
  rw [h.velocity_split] at ht
  rw [← h.velocity_eq] at ht
  rw [wedge,← h.velocity_eq]
  have hv := h.velocity_split i x
  linear_combination -(h.velocity i x) * hv - x.1 * ht

theorem wedge_error (i : Bool) (x y : Spectral.Phase) :
    |wedge (h.dynamics x) y-wedge (h.matrix i (x-saddle w i)) y| ≤
      2*(h.curvatureBound*‖x-saddle w i‖*‖x-saddle w i‖)*‖y‖ := by
  have hh := wedge_bound (h.dynamics x-h.matrix i (x-saddle w i)) y
  rw [show wedge (h.dynamics x-h.matrix i (x-saddle w i)) y =
      wedge (h.dynamics x) y-wedge (h.matrix i (x-saddle w i)) y by
        rw [wedge,wedge,wedge,Prod.fst_sub,Prod.snd_sub];ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.approx i x)
    two_pos.le) (norm_nonneg _))

end Datum.Bounds.Patch
end HeatSelection.Switch
