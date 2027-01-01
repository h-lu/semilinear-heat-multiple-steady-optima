module

public import HeatProof.ClockEndpointLimit

/-!
# Bounded clock at a fast initial well and the resulting half contribution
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

namespace Prepared
variable {P} (h : P.Prepared w)


def fastFactor (D : Datum g) (c : ℝ) := (Real.sqrt (c*(D.inertia/8)))⁻¹

theorem fastFactor_pos (D : Datum g) (hc : 0 < c) : 0 < fastFactor D c := by
  have := D.inertia_pos
  unfold fastFactor
  positivity

namespace Departure
variable {h} {b : Bool} (i : h.Departure b x)
include i

theorem velocity_size (hc : 0 < c) :
    x.2/Real.sqrt (c*h.h.energy x) ≤ fastFactor D c := by
  have hp := Real.sqrt_pos.mpr (mul_pos hc i.crossing)
  have hh := Real.sqrt_pos.mpr (mul_pos hc (by have := D.inertia_pos;positivity : 0 < D.inertia/8))
  rw [fastFactor,← one_div,div_le_div_iff₀ hp hh,one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by have := D.inertia_pos;positivity)]
  linarith only [mul_le_mul_of_nonneg_left i.energy hc.le]

theorem size :
    ‖x-saddle w b‖ ≤ P.startFactor*x.2 := by
  rw [startFactor,div_mul_eq_mul_div,le_div_iff₀' P.cpos]
  exact i.angle

theorem read_bound (hc : 0 < c) :
    |clockRead (c*h.h.energy x) (x.1-w.location b)| ≤
      Real.arsinh (P.startFactor*fastFactor D c) := by
  have hp := Real.sqrt_pos.mpr (mul_pos hc i.crossing)
  have hm : |(x.1-w.location b)/Real.sqrt (c*h.h.energy x)| ≤ P.startFactor*fastFactor D c := by
    rw [abs_div,abs_of_pos hp]
    refine (div_le_div_of_nonneg_right ((norm_fst_le _).trans i.size) hp.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (i.velocity_size hc) P.startFactor_pos.le
  apply abs_le.mpr
  refine ⟨?_,Real.arsinh_le_arsinh.mpr (abs_le.mp hm).2⟩
  rw [← Real.arsinh_neg]
  exact Real.arsinh_le_arsinh.mpr (abs_le.mp hm).1

end Departure

end Prepared

end Settings

end Datum
end HeatSelection.Switch
