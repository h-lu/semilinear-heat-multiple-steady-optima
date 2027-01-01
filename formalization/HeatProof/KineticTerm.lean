module

public import HeatProof.NearVelocity

/-!
# Kinetic and potential bounds for the exact conserved quantity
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

namespace Gentle
variable {h} {η : ℝ} (u : h.Gentle η)
include u


theorem kinetic_error (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) :
    |h.energy (q,v)-h.energy (q,0)-D.inertia/2*v^2| ≤
      6*D.inertia*η*((wellsProduct w q)^2+v^2) := by
  let E (t : ℝ) := h.energy (q,t)-D.inertia/2*t^2
  let F (t : ℝ) := h.density (q,t)*(h.dynamics (q,t)).1-D.inertia*t
  have ht (t : ℝ) (hs : t ∈ uIcc 0 v) : |t| ≤ |v| :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp (by simp : |(0:ℝ)| ≤ |v|))
      (abs_le.mp (le_refl |v|)) hs)
  have hd (t : ℝ) (hs : t ∈ uIcc 0 v) : HasDerivAt E (F t) t := by
    have hh := (h.energy_v hq ((ht _ hs).trans hv)).sub
      (((hasDerivAt_id' t).pow 2).const_mul (D.inertia/2))
    convert hh using 1
    norm_num
    ring
  have hp := D.inertia_pos
  have hk := u.pos
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t hh => (hd t hh).hasDerivWithinAt)
    (C := 4*D.inertia*η*(|wellsProduct w q|+|v|)) (fun t hh => (u.force_close hq t).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (ht t hh) _) (by positivity)))
    (convex_uIcc 0 v) left_mem_uIcc right_mem_uIcc
  simp only [E,sub_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero,Real.norm_eq_abs] at he
  rw [sub_right_comm]
  apply he.trans
  have h₁ := sq_nonneg (|wellsProduct w q|-|v|)
  rw [sub_sq,sq_abs,sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_pos hp hk).le
  have h₃ := mul_nonneg (mul_pos hp hk).le (sq_nonneg (wellsProduct w q))
  rw [mul_assoc (4*D.inertia*η),add_mul,← sq |v|,sq_abs]
  linarith only [h₂,h₃]

theorem kinetic (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) :
    D.inertia/4*v^2-(Patch.depth m + m.coef/4)*(wellsProduct w q)^2 ≤ h.energy (q,v) ∧
    h.energy (q,v) ≤ D.inertia*v^2-m.coef/8*(wellsProduct w q)^2 := by
  have hh := abs_le.mp (u.kinetic_error hq hv)
  have he := h.energy_line hq
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    u.small D.inertia_pos.le) (sq_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right u.depth (sq_nonneg (wellsProduct w q))
  constructor <;> linarith only [he,hh,h₁,h₂,mul_nonneg D.inertia_pos.le (sq_nonneg v),
    mul_nonneg m.coef_pos.le (sq_nonneg (wellsProduct w q))]

end Gentle

end Datum.Bounds.Patch
end HeatSelection.Switch
