module

public import HeatProof.InnerChoice

/-!
# Horizontal oscillation of energy at the smaller scale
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

theorem prod_diff (hq : |q| ≤ R) (hr : |r| ≤ R) :
    |wellsProduct w q - wellsProduct w r| ≤ 3*R*|q-r| := by
  rw [show wellsProduct w q - wellsProduct w r = (q+r+w.d)*(q-r) by unfold wellsProduct; ring,
    abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_of_pos w.d_pos]
  linarith only [abs_add_le q r,hq,hr,j.scale,j.pos]

theorem prod_between (hq : |q| ≤ R) (hr : |r| ≤ R)
    (ht : t ∈ uIcc q r) : |wellsProduct w t| ≤ |wellsProduct w q|+3*R*|r-q| := by
  have hx : |t-q| ≤ |r-q| := by
    rcases le_total q r with he|he
    · rw [uIcc_of_le he,mem_Icc] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr he)]
      exact sub_le_sub_right ht.2 _
    rw [uIcc_of_ge he,mem_Icc] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr he)]
    linarith only [ht.1]
  have hs := j.prod_diff (abs_between hq hr ht) hq
  have hu := (abs_abs_sub_abs_le_abs_sub _ _).trans hs
  linarith only [abs_le.mp hu,mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 3*R by have := j.pos; positivity)]

theorem horizontal_energy (hq : |q| ≤ R) (hr : |r| ≤ R)
    (hv : |v| ≤ R) : |h.energy (r,v)-h.energy (q,v)| ≤
    3*D.inertia*ξ*(|wellsProduct w q|+3*R*|r-q|+|v|)*|r-q| := by
  have hp := D.inertia_pos
  have hk := j.small
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h.energy_q ((abs_between hq hr ht).trans j.size) (hv.trans j.size)).hasDerivWithinAt)
    _ (convex_uIcc q r) left_mem_uIcc right_mem_uIcc
  intro t ht
  rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (h.density_pos _),mul_assoc (3*D.inertia)]
  exact mul_le_mul (h.density_range (t,v)).2 ((j.acceleration (abs_between hq hr ht) hv).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (j.prod_between hq hr ht) _) hk.le))
    (abs_nonneg _) (by positivity)


end Inner

end Datum.Bounds.Patch
end HeatSelection.Switch
