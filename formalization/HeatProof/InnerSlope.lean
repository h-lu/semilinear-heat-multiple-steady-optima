module

public import HeatProof.VerticalInverse

/-!
# Controlling vertical separation by the horizontal separation and the energy difference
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

variable {η c A B R ξ : ℝ}

namespace Inner
variable {h} (j : h.Inner R ξ)
include j


theorem tilt (u : h.Flat η) (hq : |q| ≤ R) (hr : |r| ≤ R)
    (hv : |v| ≤ R) (hs : |s| ≤ R) (he : |wellsProduct w q| ≤ 2*ratio m*|v|)
    (ha : 0 ≤ s*v) :
    D.inertia/4*(|s|+|v|)*(|s-v|-opening m ξ R*|r-q|) ≤
      |h.energy (r,s)-h.energy (q,v)| := by
  have hp := j.pos
  have hi := D.inertia_pos
  have hk := j.small
  have hj := ratio_pos m
  rcases le_or_gt (|s|+|v|) (3*R*|r-q|) with hn|hn
  · have ht : |s-v| ≤ opening m ξ R*|r-q| :=
      (abs_sub _ _).trans (hn.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_mul_of_one_le_right (by positivity) (ratio_ge m))
          (le_add_of_nonneg_right (by positivity))) (abs_nonneg _)))
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ht)).trans (abs_nonneg _)
  have h₁ := u.vertical_inverse (hq.trans j.size) (hv.trans j.size) (hs.trans j.size) he ha
  have h₂ := h₁.trans (abs_sub_le (h.energy (q,s)) (h.energy (r,s)) (h.energy (q,v)))
  rw [abs_sub_comm (h.energy (q,s)) (h.energy (r,s))] at h₂
  have h₃ : |wellsProduct w q|+3*R*|r-q|+|s| ≤ 3*ratio m*(|s|+|v|) := by
    linarith only [hn,he,mul_le_mul_of_nonneg_right (ratio_ge m) (abs_nonneg s),
      mul_le_mul_of_nonneg_right (ratio_ge m) (abs_nonneg v),abs_nonneg s]
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 3*D.inertia*ξ by positivity)) (abs_nonneg (r-q))
  unfold opening
  linarith only [h₂,h₄,j.horizontal_energy hq hr hs,
    show 0 ≤ D.inertia*(|s|+|v|)*R*ratio m*|r-q| by positivity]

theorem exact_slope (u : h.Flat η) (hq : |q| ≤ R) (hr : |r| ≤ R)
    (hv : |v| ≤ R) (hs : |s| ≤ R) (he : 0 ≤ h.energy (q,v))
    (hh : h.energy (r,s) = h.energy (q,v)) (ha : 0 ≤ s*v) :
    |s-v| ≤ opening m ξ R*|r-q| := by
  have hp := j.pos
  have hk := j.small
  have hj := ratio_pos m
  have he' := u.above (hq.trans j.size) (hv.trans j.size) he
  have ht := j.tilt u hq hr hv hs (he'.trans (by
    linarith only [mul_nonneg hj.le (abs_nonneg v)])) ha
  rw [hh,sub_self,abs_zero] at ht
  rcases (add_nonneg (abs_nonneg s) (abs_nonneg v)).eq_or_lt with hz|hn
  · exact (abs_sub _ _).trans (hz.ge.trans (by unfold opening;positivity))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ht
    (mul_pos (div_pos D.inertia_pos (by norm_num)) hn))

end Inner

end Datum.Bounds.Patch
end HeatSelection.Switch
