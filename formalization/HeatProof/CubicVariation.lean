module

public import HeatProof.CubicCost

/-!
# Second-variation forcing paired with the genuine stationary adjoint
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

theorem cubic_prime : deriv (fun x : ℝ => x^3) = fun x => 3*x^2 := by
  ext x
  simp

theorem cubic_second : deriv (deriv (fun x : ℝ => x^3)) = fun x => 6*x := by
  rw [cubic_prime]
  ext x
  simp
  ring

theorem q_value (D : Linearized (κ.problem R r β θ M η) A B)
    (X : H (segment r R)) :
    ∀ᵐ ξ ∂dx (segment r R), D.Q X ξ = 3*A ξ^2 * X ξ := by
  filter_upwards [D.potential X] with ξ h
  simpa only [Kernels.problem,cubic,cubic_prime] using h

theorem m_value (D : Linearized (κ.problem R r β θ M η) A B)
    (X : H (segment r R)) :
    ∀ᵐ ξ ∂dx (segment r R), D.M X ξ =
      ((exterior (segment r R)).indicator (fun _ => β) ξ - 6*A ξ*B ξ)*X ξ := by
  filter_upwards [D.weight X] with ξ h
  simpa only [multiplier,Kernels.problem,cubic,cubic_second] using h

theorem weight_sum (D : Linearized (κ.problem R r β θ M η) A B)
    (hZ : ∀ᵐ ξ ∂dx (segment r R), Z ξ = 6*A ξ*(X ξ^2+Y ξ^2)) :
    ⟪X,D.M X⟫_ℝ+⟪Y,D.M Y⟫_ℝ =
      β*(‖observe (segment r R) X‖^2+‖observe (segment r R) Y‖^2) - ⟪Z,B⟫_ℝ := by
  obtain ⟨f,hf,h₁⟩ := obs_quadratic (κ.problem R r β θ M η) X
  obtain ⟨j,hj,h₂⟩ := obs_quadratic (κ.problem R r β θ M η) Y
  change ⟪f,X⟫_ℝ = β*_ at h₁
  change ⟪j,Y⟫_ℝ = β*_ at h₂
  rw [mul_add,← h₁,← h₂,L2.inner_def,L2.inner_def,L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner X (D.M X)) (L2.integrable_inner Y (D.M Y)),
    ← integral_add (L2.integrable_inner f X) (L2.integrable_inner j Y),
    ← integral_sub ((L2.integrable_inner f X).add (L2.integrable_inner j Y))
      (L2.integrable_inner Z B)]
  apply integral_congr_ae
  filter_upwards [hf,hj,m_value D X,m_value D Y,hZ] with ξ hf hj hx hy hz
  simp only [Real.inner_apply,hf,hj,hx,hy,hz,Kernels.problem,cubic]
  ring

theorem second_source (hp : Model (κ.problem R r β θ M η))
    (ht : Triple (κ.problem R r β θ M η) A F B)
    (hj : Dirichlet J (D.Q J+Z)) :
    ⟪sourceField hp A,J⟫_ℝ = -⟪Z,B⟫_ℝ := by
  have he := D.green (adjoint_graph hp ht D)
    (f := sourceField hp A) (y := J) (j := -Z) (by rwa [sub_neg_eq_add])
  rw [inner_neg_right,real_inner_comm Z] at he
  exact he.symm

end HeatSelection.Cubic
