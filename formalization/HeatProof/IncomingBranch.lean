module

public import HeatProof.InnerSlope

/-!
# The zero-energy branch with position and velocity of opposite signs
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


structure Incoming (h : Patch m w d a δ) (x : Spectral.Phase) : Prop where
  inside : ‖x‖ ≤ h.extent
  energy : h.energy x = 0
  left : x.1 ≤ 0 → 0 ≤ x.2
  right : 0 ≤ x.1 → x.2 ≤ 0

theorem incoming_well (i : Bool) : h.Incoming (w.location i,0) := by
  have hw : |w.location i| ≤ h.extent := by
    cases i
    · simpa [Well.location] using h.pos.le
    simp only [Well.location,ite_true,abs_neg,abs_of_pos w.d_pos]
    linarith only [h.scale,h.pos]
  refine ⟨h.box hw (by simpa using h.pos.le),?_,fun _ => le_rfl,fun _ => le_rfl⟩
  have he := h.energy_line hw
  have hz : wellsProduct w (w.location i) = 0 := by cases i <;> simp [wellsProduct,Well.location]
  simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at he
  exact he.2.antisymm he.1

namespace Inner
variable {h} (j : h.Inner R ξ)
include j

theorem to_zero (u : h.Flat η) (hx : h.Incoming x) (hq : |x.1| ≤ R) :
    |x.2| ≤ opening m ξ R*|x.1| := by
  have hv := (norm_snd_le x).trans hx.inside
  have ht := j.prod_diff hq (show |(0:ℝ)| ≤ R by simpa using j.pos.le)
  rw [show wellsProduct w 0=0 by simp [wellsProduct],sub_zero,sub_zero] at ht
  have hh := u.below (hq.trans j.size) (v := x.2) hv hx.energy.le
  have hp := j.small
  have hr := ratio_pos m
  unfold opening
  linarith only [hh,mul_le_mul_of_nonneg_left ht hr.le,show 0 ≤ ξ*ratio m*|x.1| by positivity]

theorem branch (u : h.Flat η) (hx : h.Incoming x) (hy : h.Incoming y)
    (hx' : ‖x‖ ≤ R) (hy' : ‖y‖ ≤ R) :
    |x.2-y.2| ≤ opening m ξ R*|x.1-y.1| := by
  have hq : |x.1| ≤ R := (norm_fst_le x).trans hx'
  have hr : |y.1| ≤ R := (norm_fst_le y).trans hy'
  have h₁ (hh : 0 ≤ x.2*y.2) := j.exact_slope u hr hq (v := y.2) (s := x.2)
    ((norm_snd_le y).trans hy') ((norm_snd_le x).trans hx') hy.energy.ge
    (hx.energy.trans hy.energy.symm) hh
  have h₂ (hh : |x.1-y.1| = |x.1|+|y.1|) : |x.2-y.2| ≤ opening m ξ R*|x.1-y.1| := by
    rw [hh,mul_add]
    exact (abs_sub _ _).trans (add_le_add (j.to_zero u hx hq) (j.to_zero u hy hr))
  rcases le_total x.1 0 with ha|ha <;> rcases le_total y.1 0 with hb|hb
  · exact h₁ (mul_nonneg (hx.left ha) (hy.left hb))
  · apply h₂
    rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)),abs_of_nonpos ha,abs_of_nonneg hb]
    ring
  · apply h₂
    rw [abs_of_nonneg (sub_nonneg.mpr (hb.trans ha)),abs_of_nonneg ha,abs_of_nonpos hb]
    ring
  exact h₁ (mul_nonneg_of_nonpos_of_nonpos (hx.right ha) (hy.right hb))

end Inner

end Datum.Bounds.Patch
end HeatSelection.Switch
