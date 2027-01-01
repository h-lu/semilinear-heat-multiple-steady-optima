module

public import HeatProof.IndependentStates

/-!
# Uniform inversion of the state projection and control of its principal component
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

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}


def Visible (_h : Patch m w d a δ) :=
  Sheet.slopeFactor d δ*w.params.L a ≤ D.spread/2

theorem visible_lim (m : Margin b) (d : Decay D) (δ : ℝ) :
    ∀ᶠ z in D.localizing, ∀ h : Patch m z.2 d z.1 δ, h.Visible := by
  have ht := D.L_lim.const_mul (Sheet.slopeFactor d δ)
  rw [mul_zero] at ht
  exact (ht.eventually_le_const (half_pos D.spread_pos)).mono fun n hn _ => hn

theorem restore_lower (hv : h.Visible) (x y : Spectral.Phase) :
    D.spread/6*‖x-y‖ ≤ ‖(h.restore x).1-(h.restore y).1‖ := by
  let u := w.chart x-w.chart y
  have ht : ‖x-y‖ ≤ 3*‖u‖ := by
    have hh := w.unchart_size h.first h.second u
    rwa [show w.unchart u = x-y from by unfold u;rw [← map_sub,
      w.unchart_chart h.head]] at hh
  let Z := h.restore x-h.restore y
  have he : ‖(Z-embed D u).1‖ ≤ D.spread/2*‖u‖ :=
    (norm_fst_le _).trans ((h.planeLift.deviation (w.chart x) (w.chart y)).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
  have ha := norm_le_norm_sub_add (embed D u).1 Z.1
  rw [norm_sub_rev] at ha
  rw [Prod.fst_sub] at he
  change _ ≤ ‖Z.1‖
  linarith only [ha,he,D.plane_state u,mul_le_mul_of_nonneg_left ht D.spread_pos.le]

theorem restore_lip (x y : Spectral.Phase) :
    ‖h.restore x-h.restore y‖ ≤ 6*d.coeff δ*‖x-y‖ := by
  apply (h.planeLift.lift_bound _ _).trans
  rw [← map_sub]
  have hp := one_pos.trans_le (d.coeff_large h.planeLift.pos)
  linarith only [mul_le_mul_of_nonneg_left (w.chart_size h.length (x-y)) hp.le]

theorem restore_cont : Continuous h.restore :=
  h.planeLift.lift_cont.comp w.chart.continuous

theorem read_error (x y : Spectral.Phase) :
    |D.read (h.restore x-h.restore y) - (x.1-y.1)*w.heading.1| ≤
      (3*‖D.read‖*Sheet.slopeFactor d δ*w.params.L a)*‖x-y‖ := by
  have he := h.planeLift.deviation (w.chart x) (w.chart y)
  have ht := (D.read.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [map_sub D.read,read_embed,← map_sub w.chart,Real.norm_eq_abs] at ht
  have hh : (w.chart (x-y)).1 = (x.1-y.1)*w.heading.1 := by
    rw [show x-y = (x.1-y.1,x.2-y.2) from rfl,w.chart_apply]
  rw [hh] at ht
  apply ht.trans
  have hp := Sheet.slope_nn d h.planeLift.pos
  have hj : 0 ≤ w.params.L a := h.planeLift.nonneg
  linarith only [mul_le_mul_of_nonneg_left (w.chart_size h.length (x-y))
    (show 0 ≤ ‖D.read‖*Sheet.slopeFactor d δ*w.params.L a by positivity)]

end Datum.Bounds.Patch
end HeatSelection.Switch
