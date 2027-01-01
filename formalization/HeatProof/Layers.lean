module

public import HeatProof.Coercivity

/-!
# Exponential weights on an arbitrary closed segment
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s T t u μ K R : ℝ}

/-- The sum of the two endpoint exponentials, without a prefactor. -/
def shell (μ s T t : ℝ) := Real.exp (-μ*(t-s)) + Real.exp (-μ*(T-t))
def slopeShell (μ s T t : ℝ) := μ * (Real.exp (-μ*(T-t)) - Real.exp (-μ*(t-s)))

theorem shell_pos (μ s T t : ℝ) : 0 < shell μ s T t := by unfold shell;positivity
theorem shell_cont (μ s T : ℝ) : Continuous (shell μ s T) := by unfold shell;fun_prop
theorem slopeShell_cont (μ s T : ℝ) : Continuous (slopeShell μ s T) := by
  unfold slopeShell;fun_prop

theorem shell_deriv (μ s T t : ℝ) : HasDerivAt (shell μ s T) (slopeShell μ s T t) t := by
  have h₁ := (((hasDerivAt_id' t).sub_const s).const_mul (-μ)).exp
  have h₂ := (((hasDerivAt_id' t).const_sub T).const_mul (-μ)).exp
  convert h₁.add h₂ using 1
  · rfl
  unfold slopeShell
  ring

theorem slopeShell_le (hμ : 0 ≤ μ) (s T t : ℝ) :
    |slopeShell μ s T t| ≤ μ * shell μ s T t := by
  rw [slopeShell,abs_mul,abs_of_nonneg hμ]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hμ
  rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),add_comm]
  exact le_rfl

theorem shell_le (hμ : 0 ≤ μ) (ht : t ∈ Icc s T) : shell μ s T t ≤ 2 :=
  (add_le_add (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (sub_nonneg.mpr ht.1)))
    (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (sub_nonneg.mpr ht.2)))).trans_eq
    (by norm_num)

theorem shell_move (hμ : 0 ≤ μ) (h : |u-t| ≤ R) (s T : ℝ) :
    shell μ s T u ≤ Real.exp (μ*R) * shell μ s T t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [shell,shell,mul_add,← Real.exp_add,← Real.exp_add]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₁ hμ]))
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₂ hμ]))

theorem shell_integral (hμ : 0 < μ) (ht : s ≤ T) :
    (∫ r, shell μ s T r ∂dt s T) ≤ 2/μ := by
  let f (t : ℝ) := Real.exp (-μ*(T-t)) - Real.exp (-μ*(t-s))
  have hd (t : ℝ) : HasDerivAt f (μ * shell μ s T t) t := by
    have h₁ := (((hasDerivAt_id' t).sub_const s).const_mul (-μ)).exp
    have h₂ := (((hasDerivAt_id' t).const_sub T).const_mul (-μ)).exp
    convert h₂.sub h₁ using 1
    unfold shell
    ring
  rw [le_div_iff₀' hμ,← integral_const_mul,dt_integral ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((continuous_const.mul (shell_cont μ s T)).intervalIntegrable _ _)]
  simp only [f,sub_self,mul_zero,Real.exp_zero]
  linarith only [Real.exp_pos (-μ*(T-s))]

end HeatSelection
