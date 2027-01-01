module

public import HeatProof.Imaginary

/-!
# Frequency-uniform precompactness from the Poisson inverse
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}

theorem Harmonic.large (h : Harmonic D ν f j x y) (hf : ‖f‖ ≤ K) (hj : ‖j‖ ≤ K) :
    |ν| * ‖x‖ ≤ 2*K ∧ |ν| * ‖y‖ ≤ 2*K := by
  have hK := (norm_nonneg _).trans hf
  have hh := h.high.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf 2)
    (pow_le_pow_left₀ (norm_nonneg _) hj 2))
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [mul_pow,sq_abs] <;> linarith only [hh,sq_nonneg K,
      mul_nonneg (sq_nonneg ν) (sq_nonneg ‖x‖),mul_nonneg (sq_nonneg ν) (sq_nonneg ‖y‖)]

theorem diagonal.large {F X : Modes g} (h : diagonal D ν F X) (hF : ‖F‖ ≤ K) :
    |ν| * ‖X‖ ≤ 2*K := by
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def] at hF ⊢
  simp only [max_le_iff] at hF
  have h₁ := h.1.large hF.1.1 hF.1.2
  have h₂ := h.2.large hF.2.1 hF.2.2
  rw [abs_neg] at h₂
  simp only [mul_max_of_nonneg _ _ (abs_nonneg ν),max_le_iff]
  exact ⟨h₁,h₂⟩

theorem Harmonic.compact (h : Harmonic D ν f j x y) (hg : Allowed g) (hf : ‖f‖ ≤ K)
    (hj : ‖j‖ ≤ K) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    x ∈ poisson hg '' Metric.closedBall 0 (‖D.Q‖ * R + 3*K) ∧
    y ∈ poisson hg '' Metric.closedBall 0 (‖D.Q‖ * R + 3*K) := by
  obtain ⟨h₁,h₂⟩ := h.large hf hj
  constructor
  · refine ⟨_,?_,h.1.inverse hg⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_neg]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((D.Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (show _ ≤ 2*K from ?_))) hf).trans ?_)
    · rw [norm_smul,Real.norm_eq_abs];exact h₂
    linarith only
  · refine ⟨_,?_,h.2.inverse hg⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_neg]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((D.Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (show _ ≤ 2*K from ?_))) hj).trans ?_)
    · rw [norm_smul,Real.norm_eq_abs];exact h₁
    linarith only

theorem Harmonic.tendsto {X Y F J : ℕ → H g} {N : ℕ → ℝ}
    (hg : Allowed g) (h : ∀ n, Harmonic D (N n) (F n) (J n) (X n) (Y n))
    (hn : Tendsto N atTop (𝓝 ν)) (hf : Tendsto F atTop (𝓝 f)) (hj : Tendsto J atTop (𝓝 j))
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) : Harmonic D ν f j x y :=
  ⟨Dirichlet.limit hg (fun n => (h n).1) hx
      (((D.Q.continuous.continuousAt.tendsto.comp hx).sub (hn.smul hy)).sub hf),
   Dirichlet.limit hg (fun n => (h n).2) hy
      (((D.Q.continuous.continuousAt.tendsto.comp hy).add (hn.smul hx)).sub hj)⟩

end HeatSelection
