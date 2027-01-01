module

public import HeatProof.ZeroLegOrder

/-!
# Convergence to a specified well from a lower bound on the product of distances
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

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l

variable {η c : ℝ} (u : h.Flat η)
include u


theorem product_speed (ht : t ∈ S) (he : h.energy (z t) = 0) :
    |wellsProduct w (z t).1| ≤ 2*ratio m*|(h.dynamics (z t)).1| := by
  have hh := (u.speed_sandwich (l.pos_le ht) (l.vel_le ht) he.ge).1
  linarith only [u.above (l.pos_le ht) (l.vel_le ht) he.ge,
    mul_le_mul_of_nonneg_left hh (ratio_pos m).le]

theorem tendsto_site {F : Filter ℝ} (h₀ : 0 ∈ S) (he : h.energy (z 0) = 0)
    (hs : ∀ᶠ t in F, t ∈ S) (hf : Tendsto abs F atTop) (i : Bool)
    (hc : 0 < c) (hh : ∀ t ∈ S, ∀ r ∈ uIcc 0 t,
      c*|(z t).1-w.location i| ≤ |wellsProduct w (z r).1|) :
    Tendsto z F (𝓝 (w.location i,0)) := by
  have hm := mul_pos two_pos (ratio_pos m)
  have hx : Tendsto (fun t => (z t).1) F (𝓝 (w.location i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      _ ((tendsto_const_nhds (x := (2*ratio m)*(2*h.extent)/c)).div_atTop hf)
    filter_upwards [hs,hf.eventually (eventually_gt_atTop (0:ℝ))] with t ht ht'
    have hj := l.convex.ordConnected.uIcc_subset h₀ ht
    have hb := displacement_abs (s := 0) (t := t)
      (c := c*|(z t).1-w.location i|/(2*ratio m)) (fun r _ => l.qderiv r)
      (fun r hr => (div_le_iff₀' hm).mpr ((hh t ht r hr).trans (l.product_speed u (hj hr)
        ((l.conserve (hj hr) h₀).trans he))))
    rw [sub_zero,div_mul_eq_mul_div,div_le_iff₀ hm] at hb
    have ha := (abs_sub _ _).trans (add_le_add (l.pos_le ht) (l.pos_le h₀))
    rw [Real.norm_eq_abs,le_div_iff₀ ht',le_div_iff₀ hc]
    linarith only [hb,mul_le_mul_of_nonneg_right ha hm.le]
  have hp := (hx.mul (hx.add_const w.d)).abs.const_mul (ratio m)
  have hw : w.location i * (w.location i+w.d) = 0 := by cases i <;> simp [Well.location]
  rw [hw,abs_zero,mul_zero] at hp
  have hv : Tendsto (fun t => (z t).2) F (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) ?_ hp
    exact hs.mono fun _ ht => u.below (l.pos_le ht) (l.vel_le ht) ((l.conserve ht h₀).trans he).le
  exact hx.prodMk_nhds hv

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
