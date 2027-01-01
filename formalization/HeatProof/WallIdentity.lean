module

public import HeatProof.WallEven

/-!
# A periodic primitive for the difference of the eleventh coefficient and the signal cube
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

def jetPrimitive (U : ℕ → ℝ → ℝ) (t : ℝ) :=
  945*U 9 t + (135/2)*(U 1 t^2*U 5 t) + (243/2)*(U 1 t*U 3 t^2) + (297/20)*U 1 t^5

theorem HeatJets.derivative (h : HeatJets ε U) (n : ℕ) (t : ℝ) :
    HasDerivAt (U n) (deriv (U n) t) t :=
  ((h.bound n).smooth.differentiable (by simp) t).hasDerivAt

theorem HeatJets.primitive_period (h : HeatJets ε U) :
    Function.Periodic (jetPrimitive U) (cycle ε) := by
  intro t
  simp only [jetPrimitive,(h.bound 9).periodic t,(h.bound 1).periodic t,
    (h.bound 5).periodic t,(h.bound 3).periodic t]

theorem HeatJets.primitive_deriv (h : HeatJets ε U) (t : ℝ) :
    HasDerivAt (jetPrimitive U) (103950*U 11 t-(deriv (U 1) t)^3) t := by
  have h₁ := h.derivative 1 t
  have h₃ := h.derivative 3 t
  have h₅ := h.derivative 5 t
  have h₉ := h.derivative 9 t
  have hj := (((h₉.const_mul 945).add (((h₁.pow 2).mul h₅).const_mul (135/2))).add
    ((h₁.mul (h₃.pow 2)).const_mul (243/2))).add ((h₁.pow 5).const_mul (297/20))
  convert hj using 1
  · rfl
  simp only [Pi.pow_apply,h.initial,h.third,h.fifth,h.ninth]
  ring

theorem HeatJets.eleventh (h : HeatJets ε U) (hε : 0 < ε) :
    103950*(∫ t, U 11 t ∂dt 0 (cycle ε)) =
      ∫ t, (deriv (signal ε) t)^3 ∂dt 0 (cycle ε) := by
  have ht := (cycle_pos hε).le
  have ha := (h.bound 11).smooth.continuous
  have hb := (h.bound 1).diff.smooth.continuous.pow 3
  have hj := (Primitive.of_deriv_all ((continuous_const.mul ha).sub hb)
    h.primitive_deriv ht).change ht
  have he := h.primitive_period 0
  rw [zero_add] at he
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply] at hj
  erw [integral_sub ((ha.integrableOn_Icc).const_mul (103950:ℝ)) hb.integrableOn_Icc,
    integral_const_mul,he,sub_self] at hj
  rw [← h.first]
  exact sub_eq_zero.mp hj

end HeatSelection.Cubic
