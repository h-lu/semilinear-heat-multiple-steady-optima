module

public import HeatProof.LongEnergy

/-!
# Velocity away from the wells at low absolute energy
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


variable {c z : ℝ}

theorem vel_near (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (hz : 0 ≤ z) (he : h.energy (q,v) ≤ D.inertia/4*z^2) :
    |v| ≤ ratio m * |wellsProduct w q|+z := by
  have hp := ratio_pos m
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,add_sq,mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ (show 0 < D.inertia/4 by have := D.inertia_pos; positivity)
  have hj := D.inertia_pos
  linarith only [(u.kinetic hq hv).1,he,
    mul_le_mul_of_nonneg_right (ratio_bounds m).2 (sq_nonneg (wellsProduct w q)),
    show 0 ≤ D.inertia*(ratio m*|wellsProduct w q|)*z by positivity]

theorem away (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (hc : 0 < c) (hs : c ≤ |wellsProduct w q|)
    (he : -(m.coef/16*c^2) ≤ h.energy (q,v)) :
    c/(2*ratio m) ≤ |v| ∧ |(h.dynamics (q,v)).1-v| ≤ |v|/10 := by
  have hp := ratio_pos m
  have hh : |wellsProduct w q| ≤ 2*ratio m * |v| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,sq_abs]
    apply le_of_mul_le_mul_left _ (show 0 < m.coef/8 by have := m.coef_pos; positivity)
    have hb := pow_le_pow_left₀ hc.le hs 2
    rw [sq_abs] at hb
    linarith only [(u.kinetic hq hv).2,he,
      mul_le_mul_of_nonneg_left hb m.coef_pos.le,
      mul_le_mul_of_nonneg_right (ratio_bounds m).1 (sq_nonneg v),
      mul_nonneg m.coef_pos.le (sq_nonneg (wellsProduct w q))]
  refine ⟨(div_le_iff₀' (by positivity)).mpr (hs.trans hh),(u.speed hq _).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hh u.pos.le,
    mul_le_mul_of_nonneg_right u.shallow (abs_nonneg v),
    mul_le_mul_of_nonneg_right u.small (abs_nonneg v),abs_nonneg v]

theorem rightward (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (hc : 0 < c) (hs : c ≤ q)
    (he : -(m.coef/16*(c^2)^2) ≤ h.energy (q,v)) (hd : 0 ≤ (h.dynamics (q,v)).1) :
    c^2/(2*ratio m) ≤ v ∧ 0 < (h.dynamics (q,v)).1 := by
  have hm : c^2 ≤ |wellsProduct w q| :=
    (pow_le_pow_left₀ hc.le hs 2).trans ((show q^2 ≤ wellsProduct w q by
      unfold wellsProduct
      linarith only [mul_pos (hc.trans_le hs) w.d_pos]).trans (le_abs_self _))
  obtain ⟨hv',hs'⟩ := u.away hq hv (sq_pos_of_pos hc) hm he
  have hn := div_pos (sq_pos_of_pos hc) (mul_pos two_pos (ratio_pos m))
  have hu := (abs_le.mp hs')
  rcases le_total 0 v with h'|h'
  · rw [abs_of_nonneg h'] at hu hv'
    exact ⟨hv',by linarith only [hu,hv',hn]⟩
  rw [abs_of_nonpos h'] at hu hv'
  linarith only [hd,hu,hv',hn]

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
