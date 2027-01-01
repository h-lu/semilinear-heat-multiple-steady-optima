module

public import HeatProof.WaveCompact

/-!
# Positive comparison of squared amplitudes and speeds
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
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}

theorem order_three (hR : 0 ≤ R) (hq : ContinuousOn Q (Icc 0 R))
    (hp : ∀ t ∈ Icc 0 R, 0 ≤ Q t)
    (h₁ : Primitive 0 R u (fun t => 2*v t))
    (h₂ : Primitive 0 R v (fun t => w t+Q t*u t))
    (h₃ : Primitive 0 R w f) (hf : ∀ t ∈ Icc 0 R, 2*Q t*v t ≤ f t)
    (hu : 0 ≤ u 0) (hv : 0 ≤ v 0) (hw : 0 ≤ w 0) :
    ∀ t ∈ Icc 0 R, 0 ≤ u t ∧ 0 ≤ w t := by
  let g (t) := loss (u t)+loss (v t)+loss (w t)
  have hc : ContinuousOn g (Icc 0 R) :=
    ((loss_cont (h₁.continuous hR)).add (loss_cont (h₂.continuous hR))).add
      (loss_cont (h₃.continuous hR))
  have hg (t) (_ : t ∈ Icc 0 R) : 0 ≤ g t :=
    add_nonneg (add_nonneg (loss_nonneg _) (loss_nonneg _)) (loss_nonneg _)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have hq' (t) (ht : t ∈ Icc 0 R) : Q t ≤ |C| :=
    (le_abs_self _).trans ((hC _ ht).trans (le_abs_self _))
  have hU (t) : loss (u t) ≤ g t := (le_add_of_nonneg_right
    (loss_nonneg (v t))).trans (le_add_of_nonneg_right (loss_nonneg _))
  have hV (t) : loss (v t) ≤ g t := (le_add_of_nonneg_left
    (loss_nonneg (u t))).trans (le_add_of_nonneg_right (loss_nonneg _))
  have hW (t) : loss (w t) ≤ g t := le_add_of_nonneg_left (add_nonneg (loss_nonneg _) (loss_nonneg _))
  have hx := loss_estimate h₁ hu hc hg zero_le_two (Eventually.of_forall fun t => by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left ((loss_le _).trans (hV _)) zero_le_two)
  have hy := loss_estimate h₂ hv hc hg (show 0 ≤ 1+|C| by positivity) (by
    filter_upwards [dt_ae_closed 0 R] with t ht
    rw [neg_add,add_mul,one_mul]
    exact add_le_add ((loss_le _).trans (hW _)) ((loss_mul (hp _ ht) (hq' _ ht)).trans
      (mul_le_mul_of_nonneg_left (hU _) (abs_nonneg _))))
  have hz := loss_estimate h₃ hw hc hg (show 0 ≤ 2*|C| by positivity) (by
    filter_upwards [dt_ae_closed 0 R] with t ht
    exact (neg_le_neg (hf _ ht)).trans ((loss_mul (mul_nonneg zero_le_two (hp _ ht))
      (mul_le_mul_of_nonneg_left (hq' _ ht) zero_le_two)).trans
      (mul_le_mul_of_nonneg_left (hV _) (by positivity))))
  have h := gronwall_zero hc (show 0 ≤ 2+(1+|C|)+2*|C| by positivity) (fun t ht => by
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (hx t ht) (hy t ht)) (hz t ht))
  exact fun t ht => ⟨loss_eq ((hU _).trans (h _ ht)),loss_eq ((hW _).trans (h _ ht))⟩

end HeatSelection.Cubic
