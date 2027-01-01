module

public import HeatProof.DensityMargins

/-!
# Positivity of both integrated coefficients for all small data
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}


open Fits

namespace Margin
variable (m : Margin b)

def low := 1/36*D.quarticCoeff-3*m.α*(size g)^2*(size g)^2
def high := m.α*Loss.saturation m.δ (size g)/2*D.quarticCoeff
def coef := min (min (m.low/2) (m.high/2))
  (min (lateral b-2*m.α) ((lateral b-m.α*ceilingN D)/2))

theorem coef_pos : 0 < m.coef := by
  have hp : 0 < m.high :=
    mul_pos (half_pos (mul_pos m.a_pos (Loss.saturation_pos m.d_pos (size_pos D.hg).le)))
      D.quartic_pos
  exact lt_min (lt_min (half_pos m.near) (half_pos hp))
    (lt_min (sub_pos.mpr m.small) (half_pos (sub_pos.mpr m.large)))

structure Good (w : D.Well) : Prop where
  size_le : size g * w.d ≤ 1/2
  err : b.error w + ceilingN D*(m.δ*size g) ≤ m.α
  near : m.coef ≤ 1/36*w.fourth-3*m.α*(size g)^2*‖w.A‖^2
  far : m.coef ≤ m.α*Loss.saturation m.δ (size g)/2*w.fourth-2*b.error w*‖w.A‖^2
  cost : m.coef ≤ lateral b-(m.α*ceilingN D+2*b.error w)

theorem transverse : m.coef ≤ lateral b-2*m.α :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem good {w : ℕ → D.Well} {u : U g} (h : AxisLimit w u) :
    ∀ᶠ n in atTop, m.Good (w n) := by
  have hf : Tendsto (fun n => (w n).fourth) atTop (𝓝 D.quarticCoeff) :=
    h.small.level.mul (D.cont_moment.continuousAt.tendsto.comp h.second.strong)
  have he : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := h.small
  have ht := h.scale.const_mul (size g)
  rw [mul_zero] at ht
  have herr : Tendsto (fun n => b.error (w n)) atTop (𝓝 0) := by
    simpa only [error,mul_zero,zero_mul,add_zero] using
      (ht.const_mul (ceilingN D)).add ((he.mul_const b.top).const_mul 6)
  have hc := herr.add_const (ceilingN D*(m.δ*size g))
  rw [zero_add] at hc
  have hn := (hf.const_mul (1/36)).sub_const (3*m.α*(size g)^2*(size g)^2)
  have hh := (hf.const_mul (m.α*Loss.saturation m.δ (size g)/2)).sub
    ((herr.const_mul 2).mul (h.a.strong.norm.pow 2))
  rw [mul_zero,zero_mul,sub_zero] at hh
  have hz := ((herr.const_mul 2).const_add (m.α*ceilingN D)).const_sub (lateral b)
  rw [mul_zero,add_zero] at hz
  have hl : m.coef < m.low := lt_of_le_of_lt
    ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self m.near)
  have hH : m.coef < m.high := by
    have hi : m.coef ≤ m.high/2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hi,m.coef_pos]
  have hZ : m.coef < lateral b-m.α*ceilingN D := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self (sub_pos.mpr m.large))
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    hc.eventually_le_const m.local_error,hn.eventually_const_le hl,
    hh.eventually_const_le hH,hz.eventually_const_le hZ] with n ht he hn hh hz
  refine ⟨ht,he,le_trans hn (sub_le_sub_left ?_ _),hh,hz⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (w n).A_norm _)
    (by have := m.a_pos; positivity)

theorem small_good : ForSmall m.Good := forSmall fun _ h => m.good h

end Margin
end Datum.Bounds
end HeatSelection.Switch
