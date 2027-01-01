module

public import HeatProof.LinearDecay

/-!
# Uniform relative Taylor errors on the bounded state range
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {μ R B : ℝ}

def rem₁ (f : ℝ → ℝ) (a x : ℝ) := f x - f a - deriv f a * (x-a)
def rem₂ (f : ℝ → ℝ) (a x b p : ℝ) :=
  (deriv f x - deriv f a)*(p-b) + rem₁ (deriv f) a x * b

theorem small_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (R : ℝ) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a x : ℝ, |a| ≤ R → |x| ≤ R → |x-a| ≤ δ →
      |deriv f x - deriv f a| ≤ μ ∧ |rem₁ f a x| ≤ μ*|x-a| := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((hf.continuous_deriv (by norm_num)).continuousOn (s := Icc (-R) R))) μ hμ
  refine ⟨δ/2,half_pos hδ,fun a x ha hx he => ?_⟩
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hx
  have hd (s : ℝ) (hs : s ∈ uIcc a x) : ‖deriv f s - deriv f a‖ ≤ μ := by
    rw [← dist_eq_norm]
    refine (hu s (uIcc_subset_Icc h₁ h₂ hs) a h₁ ?_).le
    have h := Real.dist_le_of_mem_uIcc hs left_mem_uIcc
    rw [dist_comm a x,Real.dist_eq x a] at h
    exact (h.trans he).trans_lt (half_lt_self hδ)
  refine ⟨hd x right_mem_uIcc,?_⟩
  have H (s : ℝ) : HasDerivAt (fun r => f r - deriv f a * r)
      (deriv f s - deriv f a) s := by
    simpa only [mul_one] using! ((hf.differentiable (by norm_num) s).hasDerivAt.sub
      ((hasDerivAt_id' s).const_mul (deriv f a)))
  have h := (convex_uIcc (𝕜 := ℝ) a x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (H s).hasDerivWithinAt) hd left_mem_uIcc right_mem_uIcc
  rw [show f x - deriv f a * x - (f a - deriv f a * a) = rem₁ f a x by unfold rem₁;ring] at h
  exact h

theorem Model.small_taylor (hp : Model P) (R : ℝ) (hB : 0 ≤ B) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a x b p : ℝ, |a| ≤ R → |x| ≤ R → |b| ≤ B → |x-a| ≤ δ →
      ‖rem₁ P.f a x‖^2 + ‖rem₂ P.f a x b p‖^2 ≤ μ^2*(‖x-a‖^2+‖p-b‖^2) := by
  let d := μ/2
  have hd : 0 < d := half_pos hμ
  obtain ⟨δ,hδ,h₁⟩ := HeatSelection.small_taylor (hp.smooth.of_le (by norm_num)) R hd
  obtain ⟨ε,hε,h₂⟩ := HeatSelection.small_taylor (hp.smooth.deriv' (n := 2)) R
    (div_pos hd (show 0 < B+1 by positivity))
  refine ⟨min δ ε,lt_min hδ hε,fun a x b p ha hx hb he => ?_⟩
  obtain ⟨hu,hv⟩ := h₁ a x ha hx (le_min_iff.mp he).1
  have hw := (h₂ a x ha hx (le_min_iff.mp he).2).2
  have hj : |rem₂ P.f a x b p| ≤ d*|p-b| + d*|x-a| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    rw [abs_mul]
    have hh : |b| ≤ B+1 := hb.trans (by linarith)
    refine (mul_le_mul hw hh (abs_nonneg _) (by positivity)).trans_eq ?_
    have h : 0 < B+1 := by positivity
    field_simp
  simp only [Real.norm_eq_abs]
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hv 2)
    ((pow_le_pow_left₀ (abs_nonneg _) hj 2).trans add_sq_le)).trans ?_
  unfold d
  linarith only [mul_nonneg (sq_nonneg μ) (sq_nonneg |p-b|),
    mul_nonneg (sq_nonneg μ) (sq_nonneg |x-a|)]

end HeatSelection
