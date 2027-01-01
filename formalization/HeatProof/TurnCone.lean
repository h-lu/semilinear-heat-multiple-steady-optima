module

public import HeatProof.VelocityDial

/-!
# The cone on the positive side of the zero stationary state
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


def InCone (m : Margin b) (r : ℝ) (x : Spectral.Phase) : Prop :=
  0 < x.1 ∧ ‖x‖ ≤ r ∧ ‖x‖ ≤ ratio m*x.1

theorem InCone.segment (hx : InCone m r x) (hy : InCone m r y) (hs : s ∈ Icc (0:ℝ) 1) :
    InCone m r (x+s • (y-x)) := by
  rw [show x+s • (y-x) = (1-s) • x+s • y by module]
  have hh := norm_add_le ((1-s) • x) (s • y)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1] at hh
  have ht := sub_nonneg.mpr hs.2
  refine ⟨?_,hh.trans ?_,hh.trans ?_⟩
  · change 0 < (1-s)*x.1+s*y.1
    rcases hs.1.eq_or_lt with he|he
    · rw [← he];simpa using hx.1
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht hx.1.le) (mul_pos he hy.1)
  · linarith only [mul_le_mul_of_nonneg_left hx.2.1 ht,
      mul_le_mul_of_nonneg_left hy.2.1 hs.1]
  change _ ≤ ratio m*((1-s)*x.1+s*y.1)
  linarith only [mul_le_mul_of_nonneg_left hx.2.2 ht,mul_le_mul_of_nonneg_left hy.2.2 hs.1]

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u

theorem cone_bound (hx : ‖x‖ ≤ h.extent) (hq : 0 < x.1) (he : h.energy x ≤ 0) :
    ‖x‖ ≤ ratio m*x.1 := by
  have hl : |x.1| ≤ h.extent := (norm_fst_le x).trans hx
  have hv := u.below hl (show |x.2| ≤ h.extent from (norm_snd_le x).trans hx) he
  have hd : x.1+w.d ≤ 1 := by
    linarith only [h.scale,h.extent_lt,hl,le_abs_self x.1]
  apply max_le
  · rw [Real.norm_eq_abs,abs_of_pos hq]
    exact le_mul_of_one_le_left hq.le (ratio_ge _)
  rw [wellsProduct,abs_of_pos (mul_pos hq (add_pos hq w.d_pos))] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq.le hd) (ratio_pos _).le)

theorem phase_bound (i : Bool) (x : Spectral.Phase) :
    ‖x‖ ≤ 2*(|x.1|+|h.velocity i x|) := by
  have hh := ((h.matrix i-nilpotent).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((u.jacobian_close _).trans u.small) (norm_nonneg x))
  have hb := (norm_fst_le _).trans hh
  rw [sub_apply,Prod.fst_sub,phase_nil,Real.norm_eq_abs,← h.velocity_eq] at hb
  have hx : ‖x‖ ≤ |x.1|+|x.2| :=
    max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  linarith only [hb,hx,norm_nonneg x,abs_le.mp (abs_abs_sub_abs_le_abs_sub (h.velocity i x) x.2)]

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
