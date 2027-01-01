module

public import HeatProof.SubintervalTube

/-!
# Distance from either well along a crossing orbit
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

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u


omit u in
theorem product_at (w : D.Well) (i : Bool) (q : ℝ) :
    wellsProduct w q = (q-w.location i)*(q-w.location (!i)) := by
  cases i <;> simp [wellsProduct,Well.location,mul_comm]

theorem quiet_at {R : ℝ} (i : Bool) (hx : ‖x‖ ≤ h.extent) (hR : 0 < R)
    (hq : |x.1-w.location i| ≤ R/(2*ratio m))
    (he : h.energy x ≤ D.inertia/4*(R/2)^2) : ‖x-saddle w i‖ ≤ R := by
  have hh : |x.1| ≤ h.extent := (norm_fst_le _).trans hx
  have hp := ratio_pos m
  have hw : |wellsProduct w x.1| ≤ |x.1-w.location i| := by
    rw [product_at w i,abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    cases i
    · simp only [Bool.not_false,Well.location,ite_true,sub_neg_eq_add]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos w.d_pos];linarith only [hh,h.scale,h.extent_lt])
    simp only [Bool.not_true,Well.location,Bool.false_eq_true,ite_false,sub_zero]
    linarith only [hh,h.extent_lt]
  rw [Prod.norm_def,saddle,Prod.snd_sub,Prod.fst_sub,sub_zero]
  apply max_le
  · exact hq.trans (div_le_self hR.le (by linarith only [ratio_ge m]))
  have hv : |x.2| ≤ h.extent := (norm_snd_le _).trans hx
  have ha := u.vel_near hh hv (half_pos hR).le he
  have hb := (le_div_iff₀' (show 0 < 2*ratio m by positivity)).mp hq
  rw [Real.norm_eq_abs]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hw hp.le]

theorem required_speed {c : ℝ} (i : Bool) (hx : ‖x‖ ≤ h.extent)
    (he : 0 < h.energy x) (hv : 0 < x.2)
    (hc : c ≤ |x.1-w.location (!i)|) :
    c*|x.1-w.location i| ≤ 2*ratio m*(h.dynamics x).1 := by
  have hh : |x.1| ≤ h.extent := (norm_fst_le _).trans hx
  have hk : |x.2| ≤ h.extent := (norm_snd_le _).trans hx
  have hi := u.above hh hk he.le
  rw [product_at w i,abs_mul] at hi
  have hj := (u.speed_sandwich hh hk he.le).1
  rw [abs_of_pos ((u.direction hh hk he.le).1.mpr hv)] at hj
  linarith only [hi,mul_le_mul_of_nonneg_left hj (ratio_pos m).le,
    mul_le_mul_of_nonneg_left hc (abs_nonneg (x.1-w.location i))]

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
