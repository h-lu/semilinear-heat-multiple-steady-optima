module

public import HeatProof.SupportRuns

/-!
# A lower bound for the second differences of the value correction
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


variable {W : H g → ℝ}
include h

theorem correction_bend (hl : ValueLimit w.task W) :
    ∃ M : ℝ, ∀ u v : H g, BoundedBy u K → BoundedBy (u+v) K → BoundedBy (u-v) K →
      (W u-W (u+v))+(W u-W (u-v)) ≤ M*‖v‖^2 := by
  obtain ⟨C,hc⟩ := h.support_runs
  refine ⟨2*initialLip P+1+2*C,?_⟩
  intro u v hu hx hy
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨F,Z,i,hi,hZ⟩ := hc _ hx
  obtain ⟨G,Y,j,hj,hY⟩ := hc _ hy
  have hd : initialLip P*‖u+v-(u-v)‖ < (2*initialLip P+1)*‖v‖ := by
    rw [show u+v-(u-v)=(2:ℝ) • v by rw [two_smul];abel,
      norm_smul_of_nonneg two_pos.le]
    linarith only [norm_pos_iff.mpr hv]
  refine le_of_tendsto (((hl.diff_limit (u+v) u).comp i.long).add
    ((hl.diff_limit (u-v) u).comp j.long)) ?_
  filter_upwards [i.close j hi hj hd] with n hn
  have hh := hZ n u hu
  have hg := hY n u hu
  rw [show u-(u+v) = -v by abel,inner_neg_right,norm_neg] at hh
  rw [sub_sub_cancel] at hg
  have ha := real_inner_le_norm ((Z n 0).2-(Y n 0).2) v
  have hb : ‖(Z n 0).2-(Y n 0).2‖ ≤ ‖Z n 0-Y n 0‖ := le_max_right _ _
  have he := ha.trans (mul_le_mul_of_nonneg_right (hb.trans hn.le) (norm_nonneg v))
  rw [inner_sub_left] at he
  rw [inner_sub_left] at hh hg
  change (HeatSelection.value w.task (F n) u - _) + (HeatSelection.value w.task (G n) u - _) ≤ _
  linarith only [hh,hg,he]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
