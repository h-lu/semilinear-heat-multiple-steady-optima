module

public import HeatProof.StartTubes

/-!
# Uniform growth factors on the common initial interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}


theorem growth_bound (hc : c ≤ P.coverGain) (hs : |s| ≤ t) (he : 0 ≤ e) :
    c*(P.cutGain*e)*Real.exp (P.δ*|s|) ≤ P.rise t*e := by
  have hm := zero_le_one.trans P.cutGain_large
  have hn := zero_le_one.trans P.coverGain_large
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hc (mul_nonneg hm he))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs P.dpos.le))
      (Real.exp_pos _).le (by positivity)).trans_eq
  rw [rise,liftGain]
  ring

theorem arm_le : P.armGain+6*P.d.coeff P.δ ≤ P.coverGain := by
  unfold coverGain
  linarith only [le_abs_self P.armGain,abs_nonneg (Sheet.smoothFactor P.d P.δ)]

theorem lift_le : 6*P.d.coeff P.δ ≤ P.coverGain := by
  unfold coverGain
  linarith only [abs_nonneg P.armGain,abs_nonneg (Sheet.smoothFactor P.d P.δ)]

theorem smooth_le : 3*Sheet.smoothFactor P.d P.δ ≤ P.coverGain := by
  unfold coverGain
  linarith only [P.d.coeff_large P.dpos,abs_nonneg P.armGain,
    le_abs_self (Sheet.smoothFactor P.d P.δ)]

namespace Prepared
variable {P} (h : P.Prepared w)

open Params
namespace CommonStart
variable {h} (i : h.CommonStart T X U Y)
include i

theorem side (hs : |s| ≤ t) :
    ‖h.h.shadow (h.left T X) s-h.h.shadow (h.left U Y) s‖ ≤ P.rise t*(h.left T X).2 := by
  refine (h.h.shadow_bound _ _ _).trans (le_trans ?_
    (P.growth_bound P.lift_le hs i.positive.le))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i.bound.2
    (mul_nonneg (by norm_num) (zero_le_one.trans (P.d.coeff_large P.dpos)))) (Real.exp_pos _).le

theorem near (t : ℝ) :
    Near t (P.rise t*(h.left T X).2) (P.rise t*(h.left T X).2)
      (h.h.shadow (h.left T X)) (h.h.shadow (h.left U Y)) := by
  refine ⟨fun r hr => i.side (by rw [abs_of_nonneg hr.1];exact hr.2), fun s hs => ?_⟩
  have hn := Sheet.Jet.smooth_nn (P := h.h.planeLift)
  apply (h.h.shadow_spatial _ _ _).mono
  refine le_trans ?_ (P.growth_bound P.smooth_le
    (show |s| ≤ t from by rw [abs_of_nonneg hs.1];exact hs.2) i.positive.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i.bound.2
    (mul_nonneg (by norm_num) hn)) (Real.exp_pos _).le

theorem main (hr : r ∈ Icc 0 (P.span w T)) :
    ‖X (P.L+r)-Y (P.L+r)‖ ≤ P.rise r*(h.left T X).2 :=
  (i.entry.pair.norm_le i.start i.bound.2 i.far (t := r)
    (by rw [uIcc_of_le i.one.span_nn];exact hr)).trans
    (P.growth_bound P.arm_le (abs_of_nonneg hr.1).le i.positive.le)

theorem early (ht : t ∈ Icc 0 (P.span w T)) :
    ∀ r ∈ Icc 0 (P.L+t), ‖X r-Y r‖ ≤ P.rise t*(h.left T X).2 := by
  intro r hr
  rcases le_total r P.L with hh|hh
  · refine (i.bound.1 _ ⟨hr.1,hh⟩).trans (mul_le_mul_of_nonneg_right
      (P.liftGain_large.trans ?_) i.positive.le)
    exact le_mul_of_one_le_right P.liftGain_pos.le
      (Real.one_le_exp (mul_nonneg P.dpos.le ht.1))
  let s := r-P.L
  have hs : s ∈ Icc 0 t := ⟨sub_nonneg.mpr hh,by unfold s;linarith only [hr.2]⟩
  have he := i.entry.pair.norm_le i.start i.bound.2 i.far (t := s)
    (by rw [uIcc_of_le i.one.span_nn];exact Icc_subset_Icc_right ht.2 hs)
  rw [show P.L+s=r from add_sub_cancel _ _] at he
  exact he.trans (P.growth_bound P.arm_le (by rw [abs_of_nonneg hs.1];exact hs.2) i.positive.le)

end CommonStart

end Prepared

end Settings

end Datum
end HeatSelection.Switch
