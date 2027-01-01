module

public import HeatProof.LineResidual

/-!
# Central coordinates aligned with the two exact wells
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
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {a δ : ℝ} {d : Decay D} {X Y : E g}


open Params

def heading := -(coords D w.pair)
def chart : Spectral.Phase →L[ℝ] Spectral.Phase :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w.heading +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight vertical

def unchart : Spectral.Phase →L[ℝ] Spectral.Phase :=
  (w.heading.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ-w.heading.2 •
      (w.heading.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem chart_eq (x : Spectral.Phase) :
    w.chart x = x.1 • w.heading+x.2 • vertical := rfl

theorem chart_apply (q v : ℝ) :
    w.chart (q,v) = (q*w.heading.1,q*w.heading.2+v) := by
  simp [w.chart_eq,Prod.ext_iff,vertical]

theorem unchart_eq (x : Spectral.Phase) :
    w.unchart x = (x.1/w.heading.1,x.2-w.heading.2*(x.1/w.heading.1)) := by
  simp [unchart,div_eq_inv_mul]

theorem unchart_chart (h : 0 < w.heading.1) (x : Spectral.Phase) : w.unchart (w.chart x) = x := by
  obtain ⟨q,v⟩ := x
  rw [w.chart_apply,w.unchart_eq,mul_div_cancel_right₀ _ h.ne',mul_comm w.heading.2,
    add_sub_cancel_left]

theorem chart_unchart (h : 0 < w.heading.1) (x : Spectral.Phase) : w.chart (w.unchart x) = x := by
  rw [w.unchart_eq,w.chart_apply,div_mul_cancel₀ _ h.ne',mul_comm w.heading.2,add_sub_cancel]

theorem chart_chord (q : ℝ) : w.chart (q,0) = coords D (w.chord (-q)) := by
  simp only [w.chart_eq,zero_smul,add_zero,heading,chord,map_neg,map_smul,neg_smul,smul_neg]

def location (i : Bool) := if i then -w.d else 0

theorem chart_site (i : Bool) : w.chart (w.location i,0) = Fitted.center w i := by
  cases i <;> simp [Fitted.center,location,w.chart_chord]

theorem chart_size (h : ‖w.heading‖ ≤ 2) (x : Spectral.Phase) :
    ‖w.chart x‖ ≤ 3*‖x‖ := by
  rw [w.chart_eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,vertical_norm,mul_one]
  have hi : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have hj : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg x.1),hi,hj]

theorem unchart_size (h₁ : 1/2 ≤ w.heading.1) (h₂ : |w.heading.2| ≤ 1) (x : Spectral.Phase) :
    ‖w.unchart x‖ ≤ 3*‖x‖ := by
  have hi : |x.1| ≤ ‖x‖ := le_max_left _ _
  have hj : |x.2| ≤ ‖x‖ := le_max_right _ _
  have hp : 0 < w.heading.1 := by linarith only [h₁]
  have hh : |x.1/w.heading.1| ≤ 2*‖x‖ := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hi,mul_le_mul_of_nonneg_left h₁ (norm_nonneg x)]
  rw [w.unchart_eq,Prod.norm_def]
  apply max_le
  · exact hh.trans (by linarith [norm_nonneg x])
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [hj,hh,mul_le_of_le_one_left (abs_nonneg (x.1/w.heading.1)) h₂]

end Datum.Well
end HeatSelection.Switch
