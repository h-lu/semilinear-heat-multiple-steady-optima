module

public import HeatProof.LineEnergy

/-!
# Uniform bounds for loads and distributed sources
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

theorem grad_cut (hR : 0 < R) (ha : 0 ≤ a)
    (he : a ≤ √(2*R*a)*C) : a ≤ 2*R*C^2 := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_left _ h
  rw [← sq,mul_comm a,show 2*R*C^2*a = 2*R*a*C^2 by ring,
    ← Real.sq_sqrt (show 0 ≤ 2*R*a by positivity),← mul_pow]
  exact pow_le_pow_left₀ ha he _

theorem Line.bound (he : Line F u v f) (hc : 0 ≤ C)
    (hK : grad R v ≤ 2*R*C^2) (ht : t ∈ Icc (-R) R) : |u t| ≤ 2*R*C := by
  have hR := he.positive
  refine (he.spread hK ht).trans_eq ?_
  rw [← mul_assoc,← sq,← mul_pow,Real.sqrt_sq (by positivity)]

theorem Line.gradient (he : Line F u v f)
    (h : ∀ t ∈ Icc (-R) R, 0 ≤ u t*f t) :
    grad R v ≤ 2*R*amount F^2 := by
  apply grad_cut he.positive (grad_nonneg R v)
  refine (le_add_of_nonneg_right (integral_nonneg_of_ae (μ := dt (-R) R)
    (f := fun t => u t*f t) ?_)).trans ?_
  · filter_upwards [dt_ae_closed (-R) R] with t ht using h t ht
  rw [he.energy]
  exact (le_abs_self _).trans (he.work (fun _ ht => he.spread le_rfl ht) (Real.sqrt_nonneg _))

theorem Line.source_grad (he : Line (0 : U (segment r R)) u v f)
    (hC : 0 ≤ C) (h : ∀ t ∈ Icc (-R) R, -(u t*f t) ≤ |u t| *C) :
    grad R v ≤ 2*R*(2*R*C)^2 := by
  apply grad_cut he.positive (grad_nonneg R v)
  have hz := he.energy
  have heq : (∫ t, u t*applied (0 : U (segment r R)) t ∂dt (-R) R) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [applied_zero he.geom] with t ht
    simp only [ht,Pi.zero_apply,mul_zero]
  rw [heq,add_eq_zero_iff_eq_neg,← integral_neg] at hz
  let B := √(2*R*grad R v)
  have hi := integral_mono_ae (dt_cont_int (he.continuous.mul he.regular).neg)
    (integrable_const (B*C)) (by
      filter_upwards [dt_ae_closed (-R) R] with t ht
      exact (h _ ht).trans (mul_le_mul_of_nonneg_right (he.spread le_rfl ht) hC))
  rw [integral_const,dt_univ (neg_le_self he.positive.le),smul_eq_mul] at hi
  exact hz.le.trans (hi.trans_eq (by unfold B;ring))

end HeatSelection.Cubic
