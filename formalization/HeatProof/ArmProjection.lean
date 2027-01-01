module

public import HeatProof.CommonTime

/-!
# Recovering the difference at the cut by reversing the central flow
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

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}

variable {θ A B : ℝ}


def returnFactor (d : Decay D) (δ : ℝ) := 18*‖coords D‖*d.coeff δ*(3*‖coords D‖)

theorem return_nn (d : Decay D) (hδ : 0 < δ) : 0 ≤ returnFactor d δ := by
  have he := zero_le_one.trans (d.coeff_large hδ)
  unfold returnFactor
  positivity

theorem shadow_return (x y : Spectral.Phase) (t : ℝ) :
    ‖x-y‖ ≤ returnFactor d δ*Real.exp (δ*|t|)*‖h.shadow x t-h.shadow y t‖ := by
  have he := h.flight_bound (h.flight x t) (h.flight y t) (-t)
  rw [h.flight_add,h.flight_add,add_neg_cancel,h.flight_zero,h.flight_zero,abs_neg] at he
  have hh := h.project_bound (h.shadow x t-h.shadow y t)
  rw [show h.project (h.shadow x t-h.shadow y t) = h.flight x t - h.flight y t by
    rw [← h.project_restore (h.flight x t),← h.project_restore (h.flight y t)]
    exact (show w.unchart (coords D (_-_)) = _ from by rw [map_sub,map_sub];rfl)] at hh
  have hp := zero_le_one.trans (d.coeff_large h.planeLift.pos)
  unfold returnFactor
  linarith only [he,mul_le_mul_of_nonneg_left hh (show 0 ≤
    18*‖coords D‖*d.coeff δ*Real.exp (δ*|t|) by positivity)]

namespace Together
variable {h} (u : h.Together τ θ s X Y x y R)
include u

theorem reverse (he : ‖X 0-Y 0‖ ≤ M) (hx : ‖x-y‖ ≤ M) (hm : R ≤ M) (ht : t ∈ uIcc 0 s) :
    ‖x-y‖ ≤ returnFactor d δ*Real.exp (δ*|t|)*‖X t-Y t‖ +
      returnFactor d δ*armFactor b d δ a τ θ*Real.exp (-(θ-δ)*|t|)*M := by
  have ha := norm_le_norm_sub_add (h.shadow x t-h.shadow y t) (X t-Y t)
  rw [norm_sub_rev (h.shadow x t-h.shadow y t) (X t-Y t)] at ha
  have hh := ha.trans (add_le_add_left (u.estimate he hx hm ht) _)
  have hn := return_nn d h.planeLift.pos
  apply (h.shadow_return x y t).trans
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ returnFactor d δ*Real.exp (δ*|t|))).trans
  rw [show -(θ-δ)*|t| = δ*|t| + -θ*|t| by ring,Real.exp_add]
  exact le_of_eq (by ring)

end Together

end Datum.Bounds.Patch
end HeatSelection.Switch
