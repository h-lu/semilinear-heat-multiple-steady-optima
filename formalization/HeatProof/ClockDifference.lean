module

public import HeatProof.InverseClock

/-!
# Bounding the error of the singular clock by displacement, uniformly in duration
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


theorem bounded_increment (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hj : ∀ x, HasDerivAt j (j' x) x) (hh : ∀ x ∈ Icc a b, |j' x| ≤ M*f' x) :
    |j b-j a| ≤ M*(f b-f a) := by
  have h₁ := advance (f := fun x => M*f x-j x) (f' := fun x => M*f' x-j' x)
    (c := 0) hab (fun x _ => ((hf x).const_mul M).sub (hj x))
    (fun x hx => sub_nonneg.mpr (abs_le.mp (hh x hx)).2)
  have h₂ := advance (f := fun x => M*f x+j x) (f' := fun x => M*f' x+j' x)
    (c := 0) hab (fun x _ => ((hf x).const_mul M).add (hj x))
    (fun x hx => neg_le_iff_add_nonneg'.mp (abs_le.mp (hh x hx)).1)
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

def ClockBound (a b r M e y z : ℝ) :=
  |clockRead e z-clockRead e y-r*(b-a)| ≤ M*(z-y)

theorem read_interval (hab : a ≤ b) (he : 0 < e) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hh : ∀ x ∈ Icc a b, |f' x/clockRadius e (f x)-r| ≤ M*f' x) :
    ClockBound a b r M e (f a) (f b) := by
  have hj (x : ℝ) : HasDerivAt (fun t => clockRead e (f t)-r*t)
      (f' x/clockRadius e (f x)-r) x := by
    simpa only [Function.comp_def,mul_one] using!
      (clockRead_deriv he (hf x)).sub ((hasDerivAt_id' x).const_mul r)
  have ht := bounded_increment hab hf hj hh
  unfold ClockBound
  rwa [show clockRead e (f b)-clockRead e (f a)-r*(b-a) =
    clockRead e (f b)-r*b-(clockRead e (f a)-r*a) by ring]

end Datum.Bounds.Patch
end HeatSelection.Switch
