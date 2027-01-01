module

public import HeatProof.FastReading

/-!
# Control of scaled durations by endpoint readings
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


variable {y z : ℝ}

theorem ClockBound.balance (h : ClockBound a b r M e y z) (hm : 0 ≤ M)
    (hd : z-y ≤ 1)
    (hl : |clockRead e y-(k-1/2)*L| ≤ A)
    (hr : |clockRead e z+L/2| ≤ B) :
    |r*(b-a)+k*L| ≤ M+A+B := by
  unfold ClockBound at h
  have hh := abs_le.mp (h.trans (mul_le_of_le_one_right hm hd))
  exact abs_le.mpr ⟨by linarith only [hh,abs_le.mp hl,abs_le.mp hr],
    by linarith only [hh,abs_le.mp hl,abs_le.mp hr]⟩

theorem ClockBound.unit (h : ClockBound a b r M e y z) (hm : 0 ≤ M)
    (hd : z-y ≤ 1)
    (hl : |clockRead e y-L/2| ≤ A)
    (hr : |clockRead e z+L/2| ≤ B) :
    |r*(b-a)+L| ≤ M+A+B := by
  simpa only [one_mul] using h.balance (k := 1) hm hd
    (by rwa [show (1-(1:ℝ)/2)*L = L/2 by ring]) hr

end Datum.Bounds.Patch
end HeatSelection.Switch
