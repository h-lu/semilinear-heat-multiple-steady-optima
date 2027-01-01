module

public import HeatProof.KineticTerm

/-!
Uniform comparison of the speed and the product of distances to the wells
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


def ratio (m : Margin b) : ℝ :=
  1 + 8*D.inertia/m.coef + 4*(depth m + m.coef/4)/D.inertia

theorem ratio_ge (m : Margin b) : 1 ≤ ratio m := by
  have h₁ := D.inertia_pos
  have h₂ := m.coef_pos
  have h₃ := depth_pos m
  unfold ratio
  linarith only [show 0 ≤ 8*D.inertia/m.coef by positivity,
    show 0 ≤ 4*(depth m+m.coef/4)/D.inertia by positivity]

theorem ratio_pos (m : Margin b) : 0 < ratio m := one_pos.trans_le (ratio_ge m)

theorem ratio_bounds (m : Margin b) :
    D.inertia ≤ m.coef/8 * ratio m ^ 2 ∧
    depth m + m.coef/4 ≤ D.inertia/4 * ratio m ^ 2 := by
  have h₁ := D.inertia_pos
  have h₂ := m.coef_pos
  have h₃ := depth_pos m
  have hh : ratio m ≤ ratio m ^ 2 := le_self_pow₀ (ratio_ge m) (by decide)
  have hi := div_le_iff₀ h₂ |>.mp (show 8*D.inertia/m.coef ≤ ratio m^2 from le_trans
    (by unfold ratio; linarith only [show 0 ≤ 4*(depth m+m.coef/4)/D.inertia by positivity]) hh)
  have hj := div_le_iff₀ h₁ |>.mp (show 4*(depth m+m.coef/4)/D.inertia ≤ ratio m^2
    from le_trans (le_add_of_nonneg_left (by positivity)) hh)
  constructor <;> linarith only [hi,hj]

namespace Gentle
variable {h} {η : ℝ} (u : h.Gentle η)
include u

theorem below (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : h.energy (q,v) ≤ 0) : |v| ≤ ratio m * |wellsProduct w q| := by
  apply le_of_sq_le_sq _ (mul_nonneg (ratio_pos m).le (abs_nonneg _))
  rw [sq_abs,mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ (show 0 < D.inertia/4 by have := D.inertia_pos; positivity)
  linarith only [(u.kinetic hq hv).1,he,
    mul_le_mul_of_nonneg_right (ratio_bounds m).2 (sq_nonneg (wellsProduct w q))]

theorem above (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent)
    (he : 0 ≤ h.energy (q,v)) : |wellsProduct w q| ≤ ratio m * |v| := by
  apply le_of_sq_le_sq _ (mul_nonneg (ratio_pos m).le (abs_nonneg _))
  rw [sq_abs,mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ (show 0 < m.coef/8 by have := m.coef_pos; positivity)
  linarith only [(u.kinetic hq hv).2,he,
    mul_le_mul_of_nonneg_right (ratio_bounds m).1 (sq_nonneg v)]


end Gentle

end Datum.Bounds.Patch
end HeatSelection.Switch
