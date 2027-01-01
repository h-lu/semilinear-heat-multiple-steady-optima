module

public import HeatProof.LogSpeed
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# An exact scalar clock and its derivative on nonzero levels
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
variable {a b s t r u v k c e A B C L M R : ℝ} {f f' j j' : ℝ → ℝ}


def clockRadius (E y : ℝ) := Real.sqrt (y^2+E)

theorem clockRadius_pos (he : 0 < e) (y : ℝ) : 0 < clockRadius e y := by
  unfold clockRadius
  positivity

theorem clockRadius_sq (he : 0 ≤ e) (y : ℝ) : (clockRadius e y)^2 = y^2+e :=
  Real.sq_sqrt (by positivity)

theorem clockRadius_abs (he : 0 ≤ e) (y : ℝ) : |y| ≤ clockRadius e y :=
  Real.le_sqrt_of_sq_le (by rw [sq_abs];exact le_add_of_nonneg_right he)

theorem clockRadius_root (y e : ℝ) : Real.sqrt e ≤ clockRadius e y :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

def clockRead (E y : ℝ) := Real.arsinh (y/Real.sqrt E)

theorem clockRead_neg (e y : ℝ) : clockRead e (-y) = -clockRead e y := by
  rw [clockRead,clockRead,neg_div,Real.arsinh_neg]

theorem clockRead_deriv (he : 0 < e) (hd : HasDerivAt f v t) :
    HasDerivAt (clockRead e ∘ f) (v/clockRadius e (f t)) t := by
  have hr := Real.sqrt_pos.mpr he
  have hl := clockRadius_pos he (f t)
  have hh := (Real.hasDerivAt_arsinh _).comp t (hd.div_const (Real.sqrt e))
  have hi : Real.sqrt (1+(f t/Real.sqrt e)^2) = clockRadius e (f t)/Real.sqrt e := by
    rw [clockRadius,← Real.sqrt_div (by positivity),div_pow,Real.sq_sqrt he.le,
      add_div,div_self he.ne',add_comm]
  rw [hi] at hh
  convert hh using 1
  · rfl
  field_simp

end Datum.Bounds.Patch
end HeatSelection.Switch
