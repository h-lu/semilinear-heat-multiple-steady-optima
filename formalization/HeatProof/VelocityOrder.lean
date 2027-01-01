module

public import HeatProof.RegularComparison

/-!
# Ordering of positive energies by the vertical component along a steep chord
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


theorem larger_vertical (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) (hs : |s| ≤ h.extent)
    (he : 0 ≤ h.energy (q,v)) (ha : 0 < v) (hh : v < s) :
    h.energy (q,v) < h.energy (q,s) := by
  have hp := D.inertia_pos
  have hy := u.above hq hv he
  have hl := u.vertical_estimate hq hv hs (hy.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (ratio_pos _).le one_le_two) (abs_nonneg _)))
  rw [abs_of_pos ha,abs_of_pos (ha.trans hh),abs_of_pos (sub_pos.mpr hh)] at hl
  linarith only [(abs_le.mp hl).1,mul_pos (mul_pos hp (add_pos (ha.trans hh) ha)) (sub_pos.mpr hh)]

end Flat

namespace Narrow
variable {h} {η c R ξ : ℝ} (n : h.Narrow c R ξ)
include n

theorem steeper (u : h.Flat η) (hc : 0 < c)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (he : 0 ≤ h.energy x)
    (hv : 0 < x.2) (hh : x.2 < y.2) (ha : c*|y.1-x.1| ≤ 2*(y.2-x.2)) :
    h.energy x < h.energy y := by
  have hx₁ : |x.1| ≤ R := (norm_fst_le x).trans hx
  have hy₁ : |y.1| ≤ R := (norm_fst_le y).trans hy
  have hx₂ : |x.2| ≤ R := (norm_snd_le x).trans hx
  have hy₂ : |y.2| ≤ R := (norm_snd_le y).trans hy
  have hb := u.larger_vertical (hx₁.trans n.size) (hx₂.trans n.size) (hy₂.trans n.size) he hv hh
  by_contra! hn
  have hi : ContinuousOn (fun t => h.energy (t,y.2)) (uIcc y.1 x.1) := by
    intro t ht
    exact (h.energy_q ((abs_between hy₁ hx₁ ht).trans n.size) (hy₂.trans n.size)).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hs⟩ := (convex_uIcc y.1 x.1).isPreconnected.intermediate_value
    left_mem_uIcc right_mem_uIcc hi (show h.energy x ∈ Icc _ _ from ⟨hn,hb.le⟩)
  have ht := n.exact_slope u hx₁ (abs_between hy₁ hx₁ hr) hx₂ hy₂ he hs
    (mul_pos (hv.trans hh) hv).le
  rw [abs_of_pos (sub_pos.mpr hh)] at ht
  have hd : |r-x.1| ≤ |y.1-x.1| := by
    rw [abs_sub_comm y.1,abs_sub_comm r]
    rcases le_total y.1 x.1 with ha|ha
    · rw [uIcc_of_le ha] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg (sub_nonneg.mpr ha)]
      exact sub_le_sub_left hr.1 _
    rw [uIcc_of_ge ha] at hr
    rw [abs_of_nonpos (sub_nonpos.mpr hr.1),abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith only [hr.2]
  linarith only [ht,mul_le_mul n.slope hd (abs_nonneg _) (by positivity),ha,hh]

end Narrow

end Datum.Bounds.Patch
end HeatSelection.Switch
