module

public import HeatProof.ClockDifference

/-!
# Bounds for distance by crossing speed and by the regularized radius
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


def passFactor (i : Bool) := 2*ratio m + 4/Real.sqrt (D.inertia*h.passWeight i)

def distanceFactor (m : Margin b) (c : ℝ) := 2*ratio m/c+2

theorem distanceFactor_pos (m : Margin b) {c : ℝ} (hc : 0 < c) :
    0 < distanceFactor m c := by
  have := ratio_pos m
  unfold distanceFactor
  positivity

namespace Flat
variable {h} {η c : ℝ} (u : h.Flat η)
include u

theorem pass_factor_pos (i : Bool) : 0 < h.passFactor i := by
  have := ratio_pos m
  have := D.inertia_pos
  have := u.pass_pos i
  unfold passFactor
  positivity

theorem by_position (i : Bool) (hx : ‖x‖ ≤ h.extent) (he : 0 < h.energy x) :
    ‖x-saddle w i‖ ≤ h.passFactor i*clockRadius (h.passWeight i*h.energy x)
      (x.1-w.location i) := by
  let p := h.passWeight i
  let E := h.energy x
  let R := clockRadius (p*E) (x.1-w.location i)
  have hp : 0 < p := u.pass_pos _
  have hi := D.inertia_pos
  have hr : 0 < R := clockRadius_pos (mul_pos hp he) _
  have hj := ratio_pos m
  apply u.quiet_at i hx (mul_pos (u.pass_factor_pos i) hr)
  · apply (le_div_iff₀' (mul_pos two_pos hj)).mpr
    refine (mul_le_mul (le_add_of_nonneg_right ?_) (clockRadius_abs (mul_pos hp he).le _)
      (abs_nonneg _) (u.pass_factor_pos i).le)
    positivity
  have ht : 4/Real.sqrt (D.inertia*p)*R ≤ h.passFactor i*R :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_pos two_pos hj).le) hr.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht two_pos.le) 2)
    (div_nonneg hi.le (by norm_num)))
  have hh : p*E ≤ R^2 := by
    unfold R
    rw [clockRadius_sq (mul_pos hp he).le]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [div_pow,mul_pow,div_pow,Real.sq_sqrt (mul_pos hi hp).le]
  change E ≤ _
  field_simp
  linarith only [hh]

theorem by_speed (i : Bool) (hx : ‖x‖ ≤ h.extent) (he : 0 < h.energy x)
    (hv : 0 < x.2) (hc : 0 < c) (hs : c ≤ |x.1-w.location (!i)|) :
    ‖x-saddle w i‖ ≤ distanceFactor m c*(h.dynamics x).1 := by
  have hk : |x.1| ≤ h.extent := (norm_fst_le _).trans hx
  have hj : |x.2| ≤ h.extent := (norm_snd_le _).trans hx
  have hh := (u.speed_sandwich hk hj he.le).1
  rw [abs_of_pos ((u.direction hk hj he.le).1.mpr hv)] at hh
  have hp : 0 < (h.dynamics x).1 := (u.direction hk hj he.le).1.mpr hv
  have hm : |x.1-w.location i| ≤ 2*ratio m/c*(h.dynamics x).1 := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hc]
    exact u.required_speed i hx he hv hs
  rw [Prod.norm_def,saddle,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,
    distanceFactor,add_mul]
  exact max_le (hm.trans (le_add_of_nonneg_right (mul_pos two_pos hp).le))
    (by linarith only [hh,hm,abs_nonneg (x.1-w.location i)])

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
