module

public import HeatProof.EntryEnergy

/-!
# Low absolute energy controls the speed uniformly outside the coalescing wells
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


variable {c R η : ℝ}

def hurdle (m : Margin b) (c : ℝ) := m.coef/16*(c^2/2)^2
def pace (m : Margin b) (c : ℝ) := c^2/(8*ratio m)

theorem hurdle_pos (m : Margin b) (hc : 0 < c) : 0 < hurdle m c := by
  have hh := m.coef_pos
  unfold hurdle
  positivity

theorem pace_pos (m : Margin b) (hc : 0 < c) : 0 < pace m c := by
  have hh := ratio_pos m
  unfold pace
  positivity

theorem wells_small (hq : |q| ≤ h.extent) : |wellsProduct w q| ≤ |q| := by
  rw [wellsProduct,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_of_pos w.d_pos]
  linarith only [hq,h.extent_lt,h.scale]

theorem wells_large (hc : 0 < c) (hw : w.d ≤ c/2) (hq : c ≤ |q|) :
    c^2/2 ≤ |wellsProduct w q| := by
  have hh := abs_sub_abs_le_abs_sub q (-w.d)
  rw [abs_neg,abs_of_pos w.d_pos,sub_neg_eq_add] at hh
  rw [wellsProduct,abs_mul,show c^2/2=c*(c/2) by ring]
  exact mul_le_mul hq (by linarith only [hh,hq,hw]) (half_pos hc).le (abs_nonneg _)

namespace Flat
variable {h} (u : h.Flat η)
include u

theorem outer_speed (hx : ‖x‖ ≤ h.extent) (hc : 0 < c) (hw : w.d ≤ c/2) (hq : c ≤ |x.1|)
    (he : -hurdle m c ≤ h.energy x) : pace m c ≤ |(h.dynamics x).1| := by
  have hh := u.away (show |x.1| ≤ h.extent from (norm_fst_le x).trans hx)
    (show |x.2| ≤ h.extent from (norm_snd_le x).trans hx) (by positivity)
    (wells_large hc hw hq) he
  have hv := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hh.2)
  rw [show pace m c = (c^2/2/(2*ratio m))/2 by unfold pace;ring]
  linarith only [hh.1,hv.1,abs_nonneg x.2]

theorem quiet (hx : ‖x‖ ≤ h.extent) (hR : 0 < R)
    (hq : |x.1| ≤ R/(2*ratio m))
    (he : h.energy x ≤ D.inertia/4*(R/2)^2) : ‖x‖ ≤ R := by
  have hh : |x.1| ≤ h.extent := (norm_fst_le _).trans hx
  have hp := ratio_pos m
  apply max_le
  · exact hq.trans (div_le_self hR.le (by linarith only [ratio_ge m]))
  have hv : |x.2| ≤ h.extent := (norm_snd_le _).trans hx
  have ha := u.vel_near hh hv (half_pos hR).le he
  have hb := (le_div_iff₀' (show 0 < 2*ratio m by positivity)).mp hq
  change |x.2| ≤ R
  linarith only [ha,hb,mul_le_mul_of_nonneg_left (h.wells_small hh) hp.le]

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
