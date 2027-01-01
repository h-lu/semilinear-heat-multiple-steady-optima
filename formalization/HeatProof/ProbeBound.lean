module

public import HeatProof.SampleIntegral

/-!
# Quantitative observation error from the degree-thirteen remainder
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}

theorem Probe.estimate (hψ : Probe ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃n : ℕ⦄ ⦃d η C : ℝ⦄ ⦃u v : ℝ → ℝ⦄,
      n ≤ 11 → 0 < η → η ≤ 1 → 2*η ≤ d → 0 ≤ C →
      ContinuousOn u (Icc 0 d) → ContinuousOn v (Icc 0 d) →
      (∀ t ∈ Icc 0 d, |u t-v t| ≤ C*t^13) →
      |probeAt ψ n η u-probeAt ψ n η v| ≤ K*C*η^2 := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (1:ℝ) 2) hψ.smooth.continuous.continuousOn
  refine ⟨|B| *2^13,by positivity,?_⟩
  intro n d η C u v hn hη hη' hd hC hu hv he
  rw [probeAt,probeAt,← sub_div,abs_div,abs_of_pos (pow_pos hη n),div_le_iff₀ (by positivity),
    sample,sample,← integral_sub (hψ.integrable hη.le hd hu) (hψ.integrable hη.le hd hv),
    ← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le (μ := dt 1 2)
    (f := fun t => ψ t*u (η*t)-ψ t*v (η*t)) (integrable_const (|B| *2^13*C*η^2*η^n)) (by
      filter_upwards [dt_ae_closed 1 2] with t ht
      have ht' : 0 ≤ t := zero_le_one.trans ht.1
      have ht₁ := mul_nonneg hη.le ht'
      have ht₂ : η*t ≤ d := (mul_le_mul_of_nonneg_left ht.2 hη.le).trans (by linarith)
      have h₁ : |ψ t| ≤ |B| := (hB t ht).trans (le_abs_self B)
      have h₂ : (η*t)^13 ≤ η^(2+n)*2^13 := by
        rw [mul_pow]
        exact mul_le_mul (pow_le_pow_of_le_one hη.le hη' (by omega))
          (pow_le_pow_left₀ ht' ht.2 _) (by positivity) (by positivity)
      rw [Real.norm_eq_abs,← mul_sub,abs_mul]
      refine (mul_le_mul h₁ ((he _ ⟨ht₁,ht₂⟩).trans (mul_le_mul_of_nonneg_left h₂ hC))
        (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
      rw [pow_add]
      ring)
  rwa [integral_const,dt_univ one_le_two,smul_eq_mul,show (2:ℝ)-1 = 1 by norm_num,one_mul] at hi

theorem Extracts.estimate_poly (h : Extracts n ψ) (hn : n = 5 ∨ n = 11) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃d η C a b c j e f : ℝ⦄ ⦃u : ℝ → ℝ⦄,
      0 < η → η ≤ 1 → 2*η ≤ d → 0 ≤ C →
      ContinuousOn u (Icc 0 d) →
      (∀ t ∈ Icc 0 d, |u t-oddPolynomial a b c j e f t| ≤ C*t^13) →
      |probeAt ψ n η u-(if n = 5 then c else f)| ≤ K*C*η^2 := by
  obtain ⟨K,hK,h'⟩ := h.estimate
  refine ⟨K,hK,?_⟩
  intro d η C a b c j e f u hη hη' hd hC hu he
  rw [← h.on_poly hn hη a b c j e f]
  exact h' (by omega) hη hη' hd hC hu (by unfold oddPolynomial;fun_prop) he

end HeatSelection.Cubic
