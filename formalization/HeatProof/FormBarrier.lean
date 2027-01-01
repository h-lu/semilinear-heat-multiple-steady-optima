module

public import HeatProof.FormCalculus

/-!
# Signed exponential comparison of a forced trace
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}


theorem trace_slope (hb : ‖B‖ ≤ c) (hz : |z| * c ≤ 1)
    {x y f : E g} (h : 4*‖x‖^2 ≤ rateForm B x (y-f)) :
    2*z*B x x - c^2*‖f‖^2 ≤ rateForm B x y := by
  have hh := form_force B x (y-f) f
  rw [sub_add_cancel] at hh
  have hu := (le_abs_self _).trans (show |z*B x x| ≤ 1*‖x‖^2 by
    rw [abs_mul]
    have h₁ := (form_quad B x).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg z)).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)))
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg B) hb 2) (sq_nonneg ‖f‖)
  linarith only [hh,h,hu,hc,sq_nonneg ‖x‖]

def traceGauge (B : Form g) (z l M : ℝ) (X : ℝ → E g) (t : ℝ) :=
  Real.exp ((-2*z)*(t-l)) * B (X t) (X t) - M/z * Real.exp ((-z)*(t-l))

theorem trace_gauge_ac (B : Form g) (z l M : ℝ) (h : Primitive s t X Y) (ht : s ≤ t) :
    AbsolutelyContinuousOnInterval (traceGauge B z l M X) s t := by
  have hc : ContDiff ℝ 1 (fun r => Real.exp ((-2*z)*(r-l))) := by fun_prop
  have hd : ContDiff ℝ 1 (fun r => M/z * Real.exp ((-z)*(r-l))) := by fun_prop
  exact (hc.contDiffOn.absolutelyContinuousOnInterval.mul (quadratic_ac B h ht)).sub
    hd.contDiffOn.absolutelyContinuousOnInterval

theorem trace_gauge_rate {M : ℝ} {y : E g} (h : HasDerivAt X y t) (hz : z ≠ 0)
    (he : 2*z*B (X t) (X t) - M*Real.exp (z*(t-l)) ≤ rateForm B (X t) y) :
    0 ≤ deriv (traceGauge B z l M X) t := by
  have hq : HasDerivAt (fun r => B (X r) (X r)) (rateForm B (X t) y) t :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (fun _ => h) (fun _ => h)
  have ha := (((hasDerivAt_id' t).sub_const l).const_mul (-2*z)).exp
  have hb := (((hasDerivAt_id' t).sub_const l).const_mul (-z)).exp
  rw [show deriv (traceGauge B z l M X) t = _ from
    ((ha.mul hq).sub (hb.const_mul (M/z))).deriv]
  have hi := mul_le_mul_of_nonneg_left he (Real.exp_pos ((-2*z)*(t-l))).le
  have hj : Real.exp ((-2*z)*(t-l)) * Real.exp (z*(t-l)) = Real.exp ((-z)*(t-l)) := by
    rw [← Real.exp_add];congr 1;ring
  have hk : M/z*z = M := div_mul_cancel₀ _ hz
  rw [← hj]
  linarith only [hi,congrArg (fun a => a * Real.exp ((-2*z)*(t-l)) * Real.exp (z*(t-l))) hk]

end Spectral
end HeatSelection.Switch
