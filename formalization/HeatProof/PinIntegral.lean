module

public import HeatProof.PinError

/-!
# Weighted pair estimate with no dependence on the length of the interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}

theorem pairSq_cont (hx : ContinuousOn x (Icc s T)) (hp : ContinuousOn p (Icc s T)) :
    ContinuousOn (fun t => pairSq (x t) (p t)) (Icc s T) :=
  (hx.norm.pow 2).add (hp.norm.pow 2)

theorem weighted_int {E φ : ℝ → ℝ} (he : ContinuousOn E (Icc s T)) (hc : Continuous φ) :
    Integrable (fun t => φ t ^ 2 * E t) (dt s T) :=
  (dt_memLp ((hc.pow 2).continuousOn.mul he) 2).integrable (by norm_num)

def smallResidual (hg : Allowed g) (D : Linearized P a b) (σ μ s T : ℝ)
    (x p v q h l : Path g) :=
  ∀ᵐ t ∂dt s T, pairSq (forwardR hg D σ (x t) (p t) (v t) (h t))
    (backwardR D σ (x t) (p t) (q t) (l t)) ≤ μ^2*pairSq (x t) (p t)

theorem LineEstimate.pin (hb : LineEstimate hg D σ C) (hC : 0 < C)
    (hμ : 0 < μ) (h₀ : 12*C*μ^2 ≤ 1)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (ht : s ≤ T)
    (hr : smallResidual hg D σ μ s T x p v q h l) :
    (∫ t, pin μ s T t ^ 2 * pairSq (x t) (p t) ∂dt s T) ≤
    4*∫ t, shell μ s T t ^ 2 * pairSq (x t) (p t) ∂dt s T := by
  have hy := hx.mul ht (pinSlope_cont μ s T) (pin_deriv μ s T)
  have hz := hp.mul ht (pinSlope_cont μ s T) (pin_deriv μ s T)
  have hh := hb hy hz ht (by simp [pin_start]) (by simp [pin_end])
    (by simp [pin_start]) (by simp [pin_end])
  obtain ⟨hf,hj⟩ := residual_mem hg D σ hy hz ht
  have he := pairSq_cont (hx.primitive.continuous ht) (hp.primitive.continuous ht)
  have hi := (weighted_int he (pin_cont μ s T)).const_mul (1/2:ℝ)
  have hi' := (weighted_int he (shell_cont μ s T)).const_mul 2
  simp only [pairSq_smul] at hh
  rw [← integral_const_mul] at hh
  have h₁ := hh.trans (integral_mono_ae ((pair_integrable hf hj).const_mul C) (hi.add hi')
    (hr.mono fun t h => pin_residual hg D σ _ _ _ _ _ _ hμ hC h₀ s T t h))
  simp only [Pi.add_apply,integral_add hi hi',integral_const_mul] at h₁
  linarith only [h₁]

theorem shell_weighted {E : ℝ → ℝ} (hc : ContinuousOn E (Icc s T))
    (he : ∀ t ∈ Icc s T, E t ≤ R) (hR : 0 ≤ R) (hμ : 0 < μ) (ht : s ≤ T) :
    (∫ t, shell μ s T t ^ 2 * E t ∂dt s T) ≤ 2*R*(2/μ) := by
  have hi : Integrable (shell μ s T) (dt s T) :=
    (dt_memLp (shell_cont _ _ _).continuousOn 2).integrable (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shell_integral hμ ht)
    (mul_nonneg zero_le_two hR))
  rw [← integral_const_mul]
  refine integral_mono_ae (weighted_int hc (shell_cont _ _ _)) (hi.const_mul _) ?_
  filter_upwards [dt_ae_closed s T] with t hr
  have h₁ := (shell_pos μ s T t).le
  exact (mul_le_mul_of_nonneg_left (he t hr) (sq_nonneg _)).trans
    (by linarith only [mul_le_mul_of_nonneg_right (shell_le hμ.le hr) (mul_nonneg hR h₁)])

end HeatSelection
