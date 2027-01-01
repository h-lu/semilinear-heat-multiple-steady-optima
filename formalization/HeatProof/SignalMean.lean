module

public import HeatProof.WallIdentity

/-!
# Positive mean of the eleventh coefficient for the chosen wall derivative
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}

def adjust (x : ℝ) := 31/15+7/4*x+(-7/15)*x^2+1/6*x^3+12/5*x^4+4/3*x^5

def adjustD (x : ℝ) := 7/4+(-14/15)*x+1/2*x^2+48/5*x^3+20/3*x^4

theorem adjust_deriv (x : ℝ) : HasDerivAt adjust (adjustD x) x := by
  have h := hasDerivAt_id' x
  have h₁ := ((h.const_mul (7/4)).const_add (31/15)).add ((h.pow 2).const_mul (-7/15))
  have h₂ := ((h₁.add ((h.pow 3).const_mul (1/6))).add ((h.pow 4).const_mul (12/5))).add
    ((h.pow 5).const_mul (4/3))
  convert h₂ using 1
  · rfl
  unfold adjustD
  ring

def adjustSin (t : ℝ) := Real.sin t*adjust (Real.cos t)

theorem adjustSin_deriv (t : ℝ) :
    HasDerivAt adjustSin ((Real.cos t+Real.cos (2*t))^3-3/4) t := by
  have h := (Real.hasDerivAt_sin t).mul ((adjust_deriv (Real.cos t)).comp t
    (Real.hasDerivAt_cos t))
  convert h using 1
  · rfl
  rw [Real.cos_two_mul,Function.comp_apply]
  unfold adjust adjustD
  linear_combination (7/4+(-14/15)*Real.cos t+1/2*Real.cos t^2+
    48/5*Real.cos t^3+20/3*Real.cos t^4) * Real.sin_sq_add_cos_sq t

theorem signal_cube (hε : 0 < ε) :
    (∫ t, deriv (signal ε) t^3 ∂dt 0 (cycle ε)) = cycle ε*(ε^12*(3/4)) := by
  let Y t := ε^10*adjustSin (ε^2*t)
  let c := ε^12*(3/4)
  have hj (t) : HasDerivAt Y (deriv (signal ε) t^3-c) t := by
    have h := ((adjustSin_deriv (ε^2*t)).comp t
      ((hasDerivAt_id' t).const_mul (ε^2))).const_mul (ε^10)
    convert h using 1
    · rfl
    rw [signal_prime]
    unfold c
    ring
  have ht := (cycle_pos hε).le
  have hc : Continuous (fun t => deriv (signal ε) t^3) :=
    (signal_bound hε).diff.smooth.continuous.pow 3
  have h := (Primitive.of_deriv_all (hc.sub continuous_const) hj ht).change ht
  have he : Y (cycle ε) = Y 0 := by simp [Y,adjustSin,cycle_id hε]
  simp only [Pi.sub_apply] at h
  erw [integral_sub hc.integrableOn_Icc (integrable_const c),he,sub_self,
    integral_const,dt_univ ht,sub_zero,smul_eq_mul] at h
  exact sub_eq_zero.mp h

theorem HeatJets.positive (h : HeatJets ε U) (hε : 0 < ε) :
    0 < 103950*(∫ t, U 11 t ∂dt 0 (cycle ε)) := by
  rw [h.eleventh hε,signal_cube hε]
  have := cycle_pos hε
  positivity

end HeatSelection.Cubic
