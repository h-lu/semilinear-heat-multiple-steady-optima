module

public import HeatProof.InwardAbsorption

/-!
# Mixed increment with a bounded spatial difference of lifted points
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
variable {V : Mat g} {S : Set ℝ} {X f : ℝ → E g} {s t a b r T R M : ℝ}


open Datum
variable {D : Datum g} {d : Decay D} {L δ θ τ A : ℝ}

namespace Sheet.Jet
variable {P : Sheet d δ L} (j : P.Jet A)

include j in
theorem reverse_increment {u v : E g} (h : PairBound (u-v) R) (x y : E g) :
    ‖P.field x-P.field y-(P.field u-P.field v)‖ ≤
      L*‖x-y-(u-v)‖+A*R*‖y-v‖ := by
  have ht := j.increment h x y
  rwa [show v-y-(u-x)=x-y-(u-v) by abel,
    show P.field v-P.field y-(P.field u-P.field x) =
      P.field x-P.field y-(P.field u-P.field v) by abel,norm_sub_rev v y] at ht

theorem decay_rate (hr : δ+θ ≤ τ) (a t : ℝ) :
    Real.exp (δ*|t-a|)*Real.exp (-τ*|t-a|) ≤ Real.exp (-θ*|t-a|) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hr (abs_nonneg (t-a))]


def inwardFactor (D : Datum g) (A M : ℝ) := 1+‖D.fast‖+‖coords D‖+A*M

include j in
theorem inward_large (hm : 0 ≤ M) : 1 ≤ inwardFactor D A M := by
  unfold inwardFactor
  linarith only [norm_nonneg D.fast,norm_nonneg (coords D),mul_nonneg j.nonneg hm]

include j in
theorem inward_force {u v x y : E g} (hr : δ+θ ≤ τ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hu : PairBound (u-v) (R*Real.exp (δ*|t-a|))) (hy : ‖y-v‖ ≤ M*Real.exp (-τ*|t-a|)) :
    ‖P.field x-P.field y-(P.field u-P.field v)‖ ≤
      L*‖x-y-(u-v)‖+inwardFactor D A M*R*Real.exp (-θ*|t-a|) := by
  apply (j.reverse_increment hu x y).trans
  apply add_le_add_right
  have hp := j.nonneg
  apply (mul_le_mul_of_nonneg_left hy (show 0 ≤ A*(R*Real.exp (δ*|t-a|)) by positivity)).trans
  have h₁ := mul_le_mul_of_nonneg_left (decay_rate hr a t) (show 0 ≤ A*M*R by positivity)
  have h₂ : A*M ≤ inwardFactor D A M := le_add_of_nonneg_left (by positivity)
  linarith only [h₁,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hR)
    (Real.exp_pos (-θ*|t-a|)).le]

end Sheet.Jet
end Spectral
end HeatSelection.Switch
