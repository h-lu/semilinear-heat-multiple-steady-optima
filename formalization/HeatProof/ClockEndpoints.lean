module

public import HeatProof.ClockMotion

/-!
# Distances at the ends of a shortened central interval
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


def gap (h : P.Prepared w) (T : ℝ) (X Y : ℝ → E g) := |h.value T X-h.value T Y|

def endScale (P : Settings D K) (p : Dial) (s C : ℝ) :=
  ‖p‖*P.flightFactor*C*Real.exp (P.δ*|s|)

theorem endScale_nn (P : Settings D K) (p : Dial) (s : ℝ) (hc : 0 ≤ c) :
    0 ≤ endScale P p s c := by
  have := P.flightFactor_nn
  unfold endScale
  positivity

namespace Frame
variable {h} (i : h.Frame T X)
include i

theorem observed (j : h.Frame T Y) (p : Dial) (hs : ‖h.phase T X t-h.phase T Y t‖ ≤
    c*h.gap T X Y) (s : ℝ) :
    |p (h.phase T X (t+s))-p (h.phase T Y (t+s))| ≤ endScale P p s c*h.gap T X Y := by
  rw [← i.leg.flow,← j.leg.flow,← map_sub]
  refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((h.h.flight_bound _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs P.flightFactor_nn) (Real.exp_pos _).le)) (norm_nonneg _) |>.trans ?_)
  unfold endScale flightFactor
  exact le_of_eq (by ring)

end Frame

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem gap_lim (j : h.Runs F W) :
    Tendsto (fun n => h.gap (F n) (Z n) (W n)) atTop (𝓝 0) := by
  simpa only [gap,sub_self,abs_zero] using (i.energy.sub j.energy).abs

theorem enter_lim (hu : ∀ n, (Z n 0).1 = u) (s : ℝ) :
    Tendsto (fun n => h.phase (F n) (Z n) (P.L+s)) atTop (𝓝 (h.h.flight (h.trace u) s)) := by
  apply (((h.h.flight_data s).tendsto _).comp (i.left_lim hu)).congr
  exact fun n => (i.frame n).leg.flow _ s

theorem leave_lim (s : ℝ) :
    Tendsto (fun n => h.phase (F n) (Z n) (P.finish w (F n)-s)) atTop
      (𝓝 (h.h.flight h.goal (-s))) := by
  apply (((h.h.flight_data (-s)).tendsto _).comp i.right_lim).congr
  exact fun n => (i.frame n).leg.flow _ (-s)

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
