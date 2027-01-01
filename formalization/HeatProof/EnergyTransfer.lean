module

public import HeatProof.InteriorSlope

/-!
# Transfer of energy from the central lift at a time of bounded velocity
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


theorem transfer_factor {M : ℝ} (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃X V : E g⦄ ⦃z : Spectral.Phase⦄,
      w.params.Dynamics X V → PairBound X a → ‖V‖ ≤ M → ‖z‖ ≤ h.extent →
      ‖X-h.restore z‖ ≤ 1 →
      |h.energy z-w.params.hamilton X V| ≤ C*‖X-h.restore z‖ := by
  have hu := h.jet.vector_cont.comp w.chart.continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Spectral.Phase) h.extent).exists_bound_of_continuousOn
    hu.continuousOn
  have hn := w.params.L_nn h.fit.positive.le
  refine ⟨3*w.params.L a+M+|B|,by positivity,?_⟩
  intro X V z hd hx hv hz he
  let U := h.jet.vector (w.chart z)
  let Y := h.restore z
  have hj : ‖U‖ ≤ |B| :=
    (hB z (by rw [Metric.mem_closedBall,dist_zero_right];exact hz)).trans (le_abs_self _)
  have hy := h.restore_bound hz
  have ht : w.params.Dynamics Y U := h.fit.toValid.dynamics hy
  have hh := h.fit.toValid.trapezoid hx hy hd ht
  have hs : |symp (V+U) (Y-X)/2| ≤ (M+|B|)*‖Y-X‖ := by
    have hl := (norm_add_le V U).trans (add_le_add hv hj)
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 from two_pos),div_le_iff₀ two_pos]
    linarith only [symp_norm (V+U) (Y-X),mul_le_mul_of_nonneg_right hl (norm_nonneg (Y-X))]
  rw [norm_sub_rev] at he ⊢
  change |w.params.hamilton Y U-w.params.hamilton X V| ≤ _
  apply (abs_sub_le _ (w.params.hamilton X V+symp (V+U) (Y-X)/2) _).trans
  rw [← sub_sub,add_sub_cancel_left]
  apply (add_le_add hh hs).trans
  rw [sq,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hh' := mul_le_of_le_one_right (show 0 ≤ 3*w.params.L a from by positivity) he
  change _+ (M+|B|) ≤ _
  linarith only [hh']

end Datum.Bounds.Patch
end HeatSelection.Switch
