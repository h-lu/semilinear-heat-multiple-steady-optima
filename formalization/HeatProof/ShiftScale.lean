module

public import HeatProof.NoFastShift

/-!
# Tracking constants for small differences of the initial phase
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


open Well

def tailFactor := armFactor P.b P.d P.δ P.a P.τ P.θ

def prefixFactor (C : ℝ) := 1+(C*‖ones g‖+1)/P.angle

def cutoffRatio (B : ℝ) := Real.exp (-(P.θ+P.δ)*B)

def shiftFactor (C : ℝ) :=
  (max 1 P.tailFactor*P.prefixFactor C + 6*P.d.coeff P.δ)*Real.exp (P.θ*P.L)

theorem cutoff_pos (B : ℝ) : 0 < P.cutoffRatio B := Real.exp_pos _

theorem cutoff_le (hB : 0 ≤ B) : P.cutoffRatio B ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (add_pos P.hpos P.dpos).le) hB)

theorem cutoff_cancel (ht : t ≤ B) :
    P.cutoffRatio B*Real.exp (P.δ*t) ≤ Real.exp (-P.θ*t) := by
  rw [cutoffRatio,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ht (add_pos P.hpos P.dpos).le]

theorem prefix_large {C : ℝ} (hc : 0 ≤ C) : 1 ≤ P.prefixFactor C :=
  le_add_of_nonneg_right (div_nonneg (by positivity) P.cpos.le)

theorem shift_pos {C : ℝ} (hc : 0 ≤ C) : 0 < P.shiftFactor C := by
  have := one_pos.trans_le (P.prefix_large hc)
  have := one_pos.trans_le (P.d.coeff_large P.dpos)
  unfold shiftFactor
  positivity

theorem shift_eq (C t : ℝ) :
    P.shiftFactor C*Real.exp (-P.θ*t) =
    (max 1 P.tailFactor*P.prefixFactor C+6*P.d.coeff P.δ)*Real.exp (-P.θ*(t-P.L)) := by
  rw [shiftFactor,mul_assoc,← Real.exp_add]
  ring_nf

theorem shift_large {C : ℝ} (hc : 0 ≤ C) (ht : t ≤ P.L) :
    P.prefixFactor C ≤ P.shiftFactor C*Real.exp (-P.θ*t) := by
  rw [P.shift_eq]
  have he := Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr P.hpos.le) (sub_nonpos.mpr ht))
  have hp := zero_le_one.trans (P.prefix_large hc)
  apply le_trans (le_mul_of_one_le_right hp he)
  exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left hp (le_max_left _ _)).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (zero_le_one.trans
      (P.d.coeff_large P.dpos))))) (Real.exp_pos _).le

theorem delta_le {r : ℝ} (hr : 0 < r) (hh : ‖X t-Y t‖ ≤ r*A) :
    ‖deltaPath r⁻¹ X Y t‖ ≤ A := by
  rw [deltaPath,norm_smul_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr]
  exact hh

end Settings

end Datum
end HeatSelection.Switch
