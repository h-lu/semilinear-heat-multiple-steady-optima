module

public import HeatProof.WallRecursion

/-!
# A two-frequency wall derivative and a common period for all the coefficients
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

def cycle (ε : ℝ) := 2*Real.pi/ε^2

def signal (ε : ℝ) (t : ℝ) :=
  ε^2*(Real.sin (ε^2*t)+(1/2)*Real.sin (2*ε^2*t))

theorem cycle_pos (hε : 0 < ε) : 0 < cycle ε := by unfold cycle;positivity

theorem cycle_id (hε : 0 < ε) : ε^2*cycle ε = 2*Real.pi :=
  mul_div_cancel₀ _ (by positivity)

theorem sin_bound (hc : 0 < c) (ht : Function.Periodic Real.sin (c*T)) :
    JetBound T 1 c (fun t => Real.sin (c*t)) := by
  refine ⟨by fun_prop,fun t => by rw [mul_add,ht _],fun n t => ?_⟩
  rw [iteratedDeriv_comp_const_mul Real.contDiff_sin c,abs_mul,
    abs_of_pos (pow_pos hc _),one_mul]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_sin_le_one _ _)

theorem signal_bound (hε : 0 < ε) :
    JetBound (cycle ε) (amp ε 1) (rate ε 1) (signal ε) := by
  have h₁ := sin_bound (T := cycle ε) (sq_pos_of_pos hε)
    (by rw [cycle_id hε];exact Real.sin_periodic)
  have h₂ := sin_bound (T := cycle ε) (c := 2*ε^2) (by positivity) (by
    rw [mul_assoc,cycle_id hε]
    simpa only [two_smul, two_mul] using Real.sin_periodic.nsmul 2)
  have h₃ := h₁.mono le_rfl (show ε^2 ≤ 2*ε^2 by linarith [sq_nonneg ε])
    zero_le_one (sq_nonneg _)
  apply ((h₃.add (h₂.scale (c := 1/2) (by norm_num))).scale (sq_nonneg ε)).mono
  · unfold amp
    nlinarith [sq_nonneg ε]
  · unfold rate
    push_cast
    linarith [sq_nonneg ε]
  · positivity
  positivity

theorem signal_prime (ε t : ℝ) :
    deriv (signal ε) t = ε^4*(Real.cos (ε^2*t)+Real.cos (2*(ε^2*t))) := by
  have h := ((((hasDerivAt_id' t).const_mul (ε^2)).sin).add
    ((((hasDerivAt_id' t).const_mul (2*ε^2)).sin).const_mul (1/2))).const_mul (ε^2)
  refine h.deriv.trans ?_
  ring_nf

structure HeatJets (ε : ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  zero : U 0 = fun _ => 0
  first : U 1 = signal ε
  step : ∀ n t, divisor n*U (n+2) t = deriv (U n) t+tripleCoeff U n t
  bound : ∀ n, JetBound (cycle ε) (amp ε n) (rate ε n) (U n)

theorem jets_exist (hε : 0 < ε) : HeatJets ε (wallCoeff (signal ε)) := by
  refine ⟨wallCoeff_step _ 0,wallCoeff_step _ 1,?_,(signal_bound hε).recurse hε⟩
  intro n t
  rw [wallCoeff_step _ (n+2),evolve,mul_inv_cancel_left₀ (divisor_pos n).ne']

end HeatSelection.Cubic
