module

public import HeatProof.ZeroLegLimit

/-!
# The exact infinite time alternative selected by the incoming coordinate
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
variable {h} {z : ℝ → Spectral.Phase}

variable {η c : ℝ} (u : h.Flat η)
include u


variable (l : h.Leg (Ici 0) z)
include l

theorem goes_left (hx : h.Incoming (z 0))
    (hl : (z 0).1 ≤ -w.d) : Tendsto z atTop (𝓝 (w.location true,0)) := by
  have h₀ : (0:ℝ) ∈ Ici 0 := le_rfl
  have hm := (l.zero_order u h₀ hx.energy).1 (hx.left (hl.trans (neg_nonpos.mpr w.d_pos.le)))
  apply l.tendsto_site u h₀ hx.energy (eventually_ge_atTop 0)
    tendsto_abs_atTop_atTop true w.d_pos
  intro t ht r hr
  have hr' := l.convex.ordConnected.uIcc_subset h₀ ht hr
  rw [uIcc_of_le (mem_Ici.mp ht)] at hr
  have hh : (z r).1 ≤ (z t).1 := hm hr' ht hr.2
  have hb : (z t).1 ≤ -w.d := l.zero_left u h₀ ht hx.energy true hl
  rw [wellsProduct,abs_mul,Well.location,ite_eq_left rfl,sub_neg_eq_add]
  refine mul_le_mul (le_trans ?_ (neg_le_abs _)) ?_ (abs_nonneg _) (abs_nonneg _)
  · linarith only [hh,hb]
  rw [abs_of_nonpos (by linarith only [hb] : (z t).1+w.d ≤ 0),
    abs_of_nonpos (by linarith only [hh,hb] : (z r).1+w.d ≤ 0)]
  linarith only [hh]


theorem goes_zero (hx : h.Incoming (z 0)) (hl : -w.d < (z 0).1) :
    Tendsto z atTop (𝓝 (w.location false,0)) := by
  have h₀ : (0:ℝ) ∈ Ici 0 := le_rfl
  rcases le_or_gt (z 0).1 0 with hh|hh
  · have hm := (l.zero_order u h₀ hx.energy).1 (hx.left hh)
    apply l.tendsto_site u h₀ hx.energy (eventually_ge_atTop 0) tendsto_abs_atTop_atTop
      false (show 0 < (z 0).1+w.d by linarith only [hl])
    intro t ht r hr
    rw [uIcc_of_le (mem_Ici.mp ht)] at hr
    have hy : (z r).1 ≤ (z t).1 := hm hr.1 ht hr.2
    have hz : (z 0).1 ≤ (z r).1 := hm h₀ hr.1 hr.1
    have hb : (z t).1 ≤ 0 := l.zero_left u h₀ ht hx.energy false hh
    rw [wellsProduct,abs_mul,Well.location,ite_eq_right (by decide),sub_zero,mul_comm]
    refine mul_le_mul ?_ ((add_le_add hz le_rfl).trans (le_abs_self _))
      (by linarith only [hl]) (abs_nonneg _)
    rw [abs_of_nonpos hb,abs_of_nonpos (hy.trans hb)]
    exact neg_le_neg hy
  have hm := (l.zero_order u h₀ hx.energy).2 (hx.right hh.le)
  apply l.tendsto_site u h₀ hx.energy (eventually_ge_atTop 0) tendsto_abs_atTop_atTop
    false w.d_pos
  intro t ht r hr
  rw [uIcc_of_le (mem_Ici.mp ht)] at hr
  have hy : (z t).1 ≤ (z r).1 := hm hr.1 ht hr.2
  have hb : 0 < (z t).1 := l.zero_right u h₀ ht hx.energy false hh
  rw [wellsProduct,abs_mul,Well.location,ite_eq_right (by decide),sub_zero,mul_comm,
    abs_of_pos hb,abs_of_pos (hb.trans_le hy)]
  exact mul_le_mul hy ((le_add_of_nonneg_left (hb.le.trans hy)).trans (le_abs_self _))
    w.d_pos.le (hb.le.trans hy)

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
