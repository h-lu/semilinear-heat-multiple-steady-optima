module

public import HeatProof.ShearGrowth

/-!
# Choice of a fixed observation time for a fast entrance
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


def startFactor := 2/P.angle

theorem startFactor_pos : 0 < P.startFactor := div_pos two_pos P.cpos

def delay := 2*(1+P.startFactor)

theorem delay_large : 1 ≤ P.delay := by
  unfold delay
  linarith only [P.startFactor_pos]

theorem delay_pos : 0 < P.delay := one_pos.trans_le P.delay_large

def amplifier := 1+P.flightFactor*Real.exp (P.δ*P.delay)

theorem amplifier_pos : 0 < P.amplifier := by
  have := P.flightFactor_nn
  unfold amplifier
  positivity

def tolerance := 1/4/P.delay/(P.amplifier*P.startFactor)

theorem tolerance_pos : 0 < P.tolerance := by
  have := P.delay_pos
  have := P.amplifier_pos
  have := P.startFactor_pos
  unfold tolerance
  positivity

theorem shear : ForSmall (D := D) fun w =>
    ∀ h : P.Prepared w, h.h.Shear P.tolerance := by
  obtain ⟨r,hr,he⟩ := shear_small P.m P.d P.δ P.apos P.tolerance_pos
  exact ⟨r,hr,fun w hw h => he w hw h.h⟩

namespace Prepared
variable {P} (h : P.Prepared w)

theorem delayed (x y : Spectral.Phase) (ht : t ∈ Icc 0 P.delay) :
    ‖h.h.flight x t-h.h.flight y t‖ ≤ P.amplifier*‖x-y‖ := by
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by rw [abs_of_nonneg ht.1]; exact ht.2 : |t| ≤ P.delay) P.dpos.le)
  refine (h.h.flight_bound _ _ _).trans ((mul_le_mul_of_nonneg_left he
    (mul_nonneg P.flightFactor_nn (norm_nonneg _))).trans ?_)
  unfold amplifier
  change P.flightFactor * _ * _ ≤ _
  linarith only [norm_nonneg (x-y)]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
