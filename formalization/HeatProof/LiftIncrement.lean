module

public import HeatProof.LiftGrowth

/-!
# Decay of the tracking error relative to the entry velocity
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


def fall (r : ℝ) := P.liftGain*Real.exp (-P.θ*r)
def pairingError (r : ℝ) := 4*P.fall r*P.rise r

theorem fall_pos (r : ℝ) : 0 < P.fall r := mul_pos P.liftGain_pos (Real.exp_pos _)

theorem pairing_lim : Tendsto P.pairingError atTop (𝓝 0) := by
  have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr P.ordered))).const_mul (4*P.liftGain^2)
  rw [mul_zero] at hh
  apply hh.congr
  intro r
  simp only [pairingError,fall,rise,Function.comp_apply,id]
  rw [← mul_assoc 4 P.liftGain _,mul_mul_mul_comm (4*_) (Real.exp _) _ _,← Real.exp_add]
  ring_nf

namespace Prepared
variable {P} (h : P.Prepared w)

open Params

def lifted (T : ℝ) (X : ℝ → E g) (U : ℝ) (Y : ℝ → E g) :=
  Params.increment (h.h.shadow (h.left T X)) (h.h.shadow (h.left U Y)) (h.left T X).2

def actual (T : ℝ) (X Y : ℝ → E g) (r : ℝ) :=
  Params.increment X Y (h.left T X).2 (P.L+r)

namespace CommonStart
variable {h} (i : h.CommonStart T X U Y)
include i

theorem divide {x : E g} (hx : ‖x‖ ≤ B*(h.left T X).2) :
    ‖(h.left T X).2⁻¹ • x‖ ≤ B := by
  rw [norm_smul_of_nonneg (inv_pos.mpr i.positive).le,inv_mul_le_iff₀ i.positive,mul_comm]
  exact hx

theorem actual_le (hr : r ∈ Icc 0 (P.span w T)) :
    ‖h.actual T X Y r‖ ≤ P.rise r := i.divide (i.main hr)

theorem lifted_le (hr : 0 ≤ r) : ‖h.lifted T X U Y r‖ ≤ P.rise r :=
  i.divide (i.side (abs_of_nonneg hr).le)

theorem defect (hr : r ∈ Icc 0 (P.span w T)) :
    ‖h.lifted T X U Y r-h.actual T X Y r‖ ≤ P.fall r := by
  rw [norm_sub_rev,actual,lifted,Params.increment,Params.increment,← smul_sub]
  apply i.divide
  apply (i.estimate hr).trans
  have hs : P.armGain ≤ P.coverGain := by linarith only [P.arm_le,P.d.coeff_large P.dpos]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (zero_le_one.trans P.cutGain_large) i.positive.le)) (Real.exp_pos _).le).trans_eq
  rw [fall,liftGain]
  ring

end CommonStart

end Prepared

end Settings

end Datum
end HeatSelection.Switch
