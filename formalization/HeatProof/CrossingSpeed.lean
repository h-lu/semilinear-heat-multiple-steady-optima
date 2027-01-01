module

public import HeatProof.SpeedRatio

/-!
Positive energy excludes turns in the entire central box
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


variable {η : ℝ}

structure Flat (h : Patch m w d a δ) (η : ℝ) : Prop extends h.Gentle η where
  shallow : η*ratio m ≤ 1/100

theorem flat_lim (m : Margin b) (d : Decay D) (hδ : 0 < δ) (ht : 2*δ ≤ d.k) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ z in D.localizing, ∃ h : Patch m z.2 d z.1 δ, h.Flat η := by
  have hg : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := hg.mul_const (ratio m)
  have hc := hg.const_mul (100*D.inertia)
  rw [zero_mul] at hs
  rw [mul_zero] at hc
  filter_upwards [self_mem_nhdsWithin,hg.eventually_le_const (by norm_num : (0:ℝ)<1/100),
    hc.eventually_le_const m.coef_pos,hs.eventually_le_const (by norm_num : (0:ℝ)<1/100)]
    with η ha hb hj hk
  exact (gentle_lim m d hδ ht ha hb hj).mono fun z ⟨h,u⟩ => ⟨h,u,hk⟩

namespace Flat
variable {h} (u : h.Flat η)
include u

theorem speed_error (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : 0 ≤ h.energy (q,v)) : |(h.dynamics (q,v)).1-v| ≤ |v|/20 := by
  apply (u.speed hq v).trans
  linarith only [mul_le_mul_of_nonneg_left (u.above hq hv he) u.pos.le,
    mul_le_mul_of_nonneg_right u.shallow (abs_nonneg v),
    mul_le_mul_of_nonneg_right u.small (abs_nonneg v),abs_nonneg v]

theorem speed_sandwich (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : 0 ≤ h.energy (q,v)) :
    |v|/2 ≤ |(h.dynamics (q,v)).1| ∧ |(h.dynamics (q,v)).1| ≤ 2*|v| := by
  have hs := (abs_abs_sub_abs_le_abs_sub _ _).trans (u.speed_error hq hv he)
  constructor <;> linarith only [abs_le.mp hs,abs_nonneg v]

theorem vertical_ne (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : 0 < h.energy (q,v)) : v ≠ 0 := by
  rintro rfl
  linarith only [he,(u.kinetic hq hv).2,
    mul_nonneg m.coef_pos.le (sq_nonneg (wellsProduct w q))]

theorem no_turn (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : 0 < h.energy (q,v)) : (h.dynamics (q,v)).1 ≠ 0 :=
  abs_pos.mp ((half_pos (abs_pos.mpr (u.vertical_ne hq hv he))).trans_le
    (u.speed_sandwich hq hv he.le).1)

theorem direction (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : 0 ≤ h.energy (q,v)) :
    (0 < (h.dynamics (q,v)).1 ↔ 0 < v) ∧ ((h.dynamics (q,v)).1 < 0 ↔ v < 0) := by
  have hh := abs_le.mp (u.speed_error hq hv he)
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv] at hh
    constructor <;> constructor <;> intro hh' <;> linarith only [hh,hv,hh']
  rw [abs_of_nonpos hv] at hh
  constructor <;> constructor <;> intro hh' <;> linarith only [hh,hv,hh']


end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
