module

public import HeatProof.IncomingLimit

/-!
# The outgoing zero level tends to the origin backwards in time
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
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg (Iic 0) z)
include l

variable {η c : ℝ} (u : h.Flat η)
include u


theorem from_zero (he : h.energy (z 0) = 0) (hq : 0 < (z 0).1) (hv : 0 < (z 0).2) :
    Tendsto z atBot (𝓝 (w.location false,0)) := by
  have h₀ : (0:ℝ) ∈ Iic 0 := le_rfl
  have hm := (l.zero_order u h₀ he).1 hv.le
  apply l.tendsto_site u h₀ he (eventually_le_atBot 0) tendsto_abs_atBot_atTop false w.d_pos
  intro t ht r hr
  rw [uIcc_of_ge (mem_Iic.mp ht)] at hr
  have hy : (z t).1 ≤ (z r).1 := hm ht hr.2 hr.1
  have hb : 0 < (z t).1 := l.zero_right u h₀ ht he false hq
  rw [wellsProduct,abs_mul,Well.location,ite_eq_right (by decide),sub_zero,mul_comm,
    abs_of_pos hb,abs_of_pos (hb.trans_le hy)]
  exact mul_le_mul hy ((le_add_of_nonneg_left (hb.le.trans hy)).trans (le_abs_self _))
    w.d_pos.le (hb.le.trans hy)

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
