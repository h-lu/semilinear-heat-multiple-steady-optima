module

public import HeatProof.AdaptedCoordinates

/-!
# A common central domain and quantitative choices before taking long horizons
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
namespace Datum
variable {D : Datum g} {δ a τ : ℝ} {d : Decay D}


open Params

theorem heading_lim (D : Datum g) : Tendsto (fun z => z.2.heading) D.localizing (𝓝 horizontal) := by
  have hh := (((coords D).continuous.tendsto _).comp D.axis_lim).neg
  simp only [Function.comp_def,map_neg,neg_neg,coords_eq,D.pos_axis,D.vel_axis] at hh
  simpa only [Well.heading,coords_eq,Prod.neg_mk,horizontal] using hh

theorem scale_lim (D : Datum g) : Tendsto (fun z => z.2.d) D.localizing (𝓝 0) :=
  nested_lim (f := fun w => w.d) (fun _ h => h.scale)

namespace Bounds
variable {b : Bounds D} {w : D.Well} {m : Margin b}

def widthFactor (b : Bounds D) (d : Decay D) (δ : ℝ) :=
  4+b.extent+3 * |Sheet.smoothFactor d δ|

theorem width_large (b : Bounds D) (d : Decay D) (δ : ℝ) : 4 < widthFactor b d δ :=
  lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ b.extent_pos) (by positivity)

def radius (b : Bounds D) (d : Decay D) (δ a : ℝ) := a / widthFactor b d δ

theorem radius_positive (b : Bounds D) (d : Decay D) (δ : ℝ) (ha : 0 < a) :
    0 < radius b d δ a := div_pos ha (lt_trans (by norm_num) (width_large _ _ _))

def costError (b : Bounds D) (d : Decay D) (δ a : ℝ) (w : D.Well) :=
  Params.Valid.errorFactor d δ*(3*b.extent^2*w.params.K a)^2

structure Patch (m : Margin b) (w : D.Well) (d : Decay D) (a δ : ℝ) : Prop where
  fit : w.Fitted d a δ
  valid : Valid m w
  small : w.d < b.radius d δ a / 8
  first : 1/2 ≤ w.heading.1
  second : |w.heading.2| ≤ 1
  length : ‖w.heading‖ ≤ 2
  area : 2*(Sheet.slopeFactor d δ*w.params.L a)^2 ≤ D.inertia/2
  cost : b.costError d δ a w ≤ m.coef/4
  roots : ∀ i, D.Root (w.V i) (w.rate i) ∧ w.rate i ≤ δ

theorem patch_lim (m : Margin b) (d : Decay D) (hδ : 0 < δ) (ht : 2*δ ≤ d.k) :
    ∀ᶠ z in D.localizing, Patch m z.2 d z.1 δ := by
  have hs : ∀ᶠ z in D.localizing, z.2.d < b.radius d δ z.1 / 8 := by
    apply nest.mpr
    filter_upwards [self_mem_nhdsWithin] with a ha
    apply forSmall
    intro w h
    exact h.scale.eventually_lt_const (div_pos (radius_positive b d δ ha) (by norm_num))
  have hi := (((D.L_lim.const_mul (Sheet.slopeFactor d δ)).pow 2).const_mul 2)
  have hc := (((D.K_lim.const_mul (3*b.extent^2)).pow 2).const_mul (Params.Valid.errorFactor d δ))
  have hx := D.heading_lim.fst_nhds
  have hy := D.heading_lim.snd_nhds.abs
  have hn := D.heading_lim.norm
  rw [horizontal_norm] at hn
  simp only [horizontal,abs_zero,mul_zero,zero_pow (by norm_num : 2 ≠ 0)] at hx hy hi hc
  filter_upwards [fitted_lim d hδ ht,(valid_small m).nested,hs,
    hx.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),hy.eventually_le_const one_pos,
    hn.eventually_le_const (by norm_num : (1:ℝ) < 2),
    hi.eventually_le_const (half_pos D.inertia_pos),
    hc.eventually_le_const (div_pos m.coef_pos (show (0:ℝ)<4 by norm_num)),D.slow_lim hδ]
    with z ha hv h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨ha,hv,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Bounds

end Datum
end HeatSelection.Switch
