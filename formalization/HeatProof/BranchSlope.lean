module

public import HeatProof.VerticalEnergy

/-!
Uniformly small slopes of the positive and negative speed branches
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


def opening (m : Margin b) (η R : ℝ) := 3*R*ratio m + 36*η*ratio m

variable {η : ℝ}
namespace Flat
variable {h} (u : h.Flat η)
include u

theorem opening_pos : 0 < opening m η h.extent := by
  have hp := h.pos
  have hr := ratio_pos m
  have he := u.pos
  unfold opening
  positivity

theorem branch_slope (hq : |q| ≤ h.extent) (hr : |r| ≤ h.extent)
    (hv : |v| ≤ h.extent) (hs : |s| ≤ h.extent)
    (he : 0 ≤ h.energy (q,v)) (hh : h.energy (r,s) = h.energy (q,v))
    (ha : 0 ≤ s*v) : |s-v| ≤ opening m η h.extent * |r-q| := by
  have hp := h.pos
  have hi := D.inertia_pos
  have hk := u.pos
  have hj := ratio_pos m
  rcases le_or_gt (|s|+|v|) (3*h.extent*|r-q|) with hn|hn
  · exact (abs_sub _ _).trans (hn.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_mul_of_one_le_right (by positivity) (ratio_ge m))
        (le_add_of_nonneg_right (by positivity))) (abs_nonneg _)))
  have hw : 0 < |s|+|v| := (by positivity : 0 ≤ 3*h.extent*|r-q|).trans_lt hn
  have h₁ := u.vertical_lower hq hv hs he ha
  rw [← hh,abs_sub_comm (h.energy _ )] at h₁
  have h₂ := h₁.trans (u.horizontal_energy hq hr hs)
  have h₃ : |wellsProduct w q|+3*h.extent*|r-q|+|s| ≤ 3*ratio m*(|s|+|v|) := by
    linarith only [hn,u.above hq hv he,mul_le_mul_of_nonneg_right (ratio_ge m) (abs_nonneg s),
      mul_le_mul_of_nonneg_right (ratio_ge m) (abs_nonneg v),abs_nonneg v,abs_nonneg s]
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 36*η*ratio m ≤ opening m η h.extent
    from le_add_of_nonneg_left (by positivity)) (abs_nonneg _))
  apply le_of_mul_le_mul_left _ (mul_pos hi hw)
  linarith only [h₂,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 3*D.inertia*η by positivity)) (abs_nonneg (r-q))]

theorem zero_slope (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : h.energy (q,v) ≤ 0) : |v| ≤ opening m η h.extent*|q| := by
  have ht := h.prod_diff hq (show |(0:ℝ)| ≤ h.extent by simpa using h.pos.le)
  simp only [wellsProduct,zero_mul,sub_zero] at ht
  have h₁ := h.pos
  have h₂ := u.pos
  have h₃ := ratio_pos m
  apply (u.below hq hv he).trans
  apply (mul_le_mul_of_nonneg_left ht h₃.le).trans
  unfold opening
  linarith only [show 0 ≤ η*ratio m*|q| by positivity]


end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
