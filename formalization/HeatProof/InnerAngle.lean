module

public import HeatProof.IncomingBranch

/-!
# Choosing the inner box after the uniform entry angle is known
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


structure Narrow (h : Patch m w d a δ) (c R ξ : ℝ) : Prop extends h.Inner R ξ where
  within : R ≤ c
  slope : opening m ξ R ≤ c/4
  unit : opening m ξ R ≤ 1/4

theorem narrow_small (m : Margin b) (d : Decay D) (hδ : 0 < δ) (ht : 2*δ ≤ d.k)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ R ξ : ℝ, 0 < R ∧ 0 < ξ ∧ ForSmall (D := D) (fun w =>
      ∀ h : Patch m w d a δ, h.Narrow c R ξ) := by
  let ξ := min c 1/(200*ratio m)
  have hp := ratio_pos m
  have hx : 0 < ξ := by unfold ξ;positivity
  obtain ⟨R,⟨hR,hr⟩,e,he,hh⟩ := inner_small m d hδ ht ha hx (lt_min hc hx)
  have hn : ξ*(200*ratio m)=min c 1 := div_mul_cancel₀ _ (by positivity)
  have hb := mul_le_mul_of_nonneg_right (le_min_iff.mp hr).2 hp.le
  refine ⟨R,ξ,hR,hx,e,he,fun w hw h => ⟨hh w hw h,(le_min_iff.mp hr).1,?_,?_⟩⟩
  · unfold opening
    linarith only [hn,hb,min_le_left c 1,hc]
  unfold opening
  linarith only [hn,hb,min_le_right c 1]

namespace Narrow
variable {h} (n : h.Narrow c R ξ)
include n

theorem absorb (u : h.Flat η) (hc : 0 < c) (hx : h.Incoming x) (hy : h.Incoming y)
    (hx' : ‖x‖ ≤ R) (hy' : ‖y‖ ≤ R)
    (he : ‖x-y‖ ≤ (B+|x.2-y.2|)/c) : ‖x-y‖ ≤ 2/c*B := by
  have hh := (n.branch u hx hy hx' hy').trans (mul_le_mul n.slope
    (show |x.1-y.1| ≤ ‖x-y‖ from norm_fst_le (x-y)) (abs_nonneg _) (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [(le_div_iff₀ hc).mp he,hh,mul_nonneg hc.le (norm_nonneg (x-y))]

theorem horizontal (u : h.Flat η) (hx : h.Incoming x) (hy : h.Incoming y)
    (hx' : ‖x‖ ≤ R) (hy' : ‖y‖ ≤ R) : ‖x-y‖ = |x.1-y.1| := by
  have hh := (n.branch u hx hy hx' hy').trans (mul_le_of_le_one_left
    (abs_nonneg _) (n.unit.trans (by norm_num)))
  exact max_eq_left hh

end Narrow

end Datum.Bounds.Patch
end HeatSelection.Switch
