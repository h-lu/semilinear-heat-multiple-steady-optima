module

public import HeatProof.PassClock

/-!
# Flight time in the velocity coordinate through a turn on a negative level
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


def bendFactor (m : Margin b) (w : D.Well) := 2*ratio m/(w.rate false)^2

def bendConstant := h.bendError*(bendFactor m w)^2*(bendFactor m w*(2*w.rate false))

include h in
theorem bendFactor_pos : 0 < bendFactor m w :=
  div_pos (mul_pos two_pos (ratio_pos _)) (sq_pos_of_pos (h.roots false).1.pos)

structure TightTurn (h : Patch m w d a δ) (r : ℝ) : Prop extends h.Turning r where
  tiny : h.bendError*(bendFactor m w)^2*r ≤ 1/2

theorem tight_turn : ∃ r, h.TightTurn r := by
  obtain ⟨R,hR⟩ := h.turning
  have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := hh.const_mul (h.bendError*(bendFactor m w)^2)
  rw [mul_zero] at hl
  obtain ⟨r,⟨hr,ht⟩,he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hR.pos)).and
    (hl.eventually_le_const (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨r,⟨hr,ht.trans hR.small,?_⟩,he⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht h.turnError_nn)
    (mul_nonneg (by norm_num) (ratio_pos _).le)).trans hR.quiet

theorem Flat.bend_constant_nn {h : Patch m w d a δ} {η : ℝ} (u : h.Flat η) :
    0 ≤ h.bendConstant := by
  have := u.bend_nn
  have := h.bendFactor_pos
  have := (h.roots false).1.pos
  unfold bendConstant
  positivity

namespace TightTurn
variable {h} (j : h.TightTurn r) {η : ℝ} (u : h.Flat η)
include j u

theorem read (hx : InCone m r x) (he : h.energy x < 0) :
    |h.accel x/clockRadius (h.normalization false*(-h.energy x)) (h.velocity false x)-
      w.rate false| ≤ h.bendConstant*h.accel x := by
  have hm := j.accel_pos hx
  have hp := (h.roots false).1.pos
  have hd : ‖x‖ ≤ bendFactor m w*h.accel x := by
    unfold bendFactor
    rw [div_mul_eq_mul_div,le_div_iff₀' (sq_pos_of_pos hp)]
    linarith only [mul_le_mul_of_nonneg_left hx.2.2 (sq_nonneg (w.rate false)),
      mul_le_mul_of_nonneg_left (j.speed hx) (ratio_pos m).le]
  let p := clockRadius (h.normalization false*(-h.energy x)) (h.velocity false x)
  have ht := mul_pos (u.norm_pos false) (neg_pos.mpr he)
  have hl : 0 < p := clockRadius_pos ht _
  have hf : |h.accel x^2-(w.rate false)^2*p^2| ≤ h.bendError*‖x‖^3 := by
    unfold p
    rw [clockRadius_sq ht.le,mul_neg,← sub_eq_add_neg]
    exact u.bend_residual (hx.2.1.trans j.small)
  have hk := small_cubic u.bend_nn (norm_nonneg _) hl hp hd hx.2.1 j.tiny hf
  apply ratio_error u.bend_nn (norm_nonneg _) hl hp hm hd _ hf
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left hk h.bendFactor_pos.le)

end TightTurn

end Datum.Bounds.Patch
end HeatSelection.Switch
