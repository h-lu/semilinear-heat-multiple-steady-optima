module

public import HeatProof.CubicVariation

/-!
# The scaled frequency form on normalized distributed directions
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

theorem failed_scaled (hp : Model (κ.problem R r β θ M η))
    (ht : Triple (κ.problem R r β θ M η) A F B)
    (D : Linearized (κ.problem R r β θ M η) A B)
    (hf : ¬StrictFrequency (κ.problem R r β θ M η) A) :
    ∃ (ν : ℝ) (G I : U (segment r R)) (X Y : H (segment r R)),
      Harmonic D ν (inject hp.geometry G) (inject hp.geometry I) X Y ∧
      amount G^2+amount I^2 = 1 ∧ harmonicCost D G I X Y ≤ 0 := by
  obtain ⟨ν,G,I,X,Y,he,hX,hc⟩ := failed_direction ht hp D hf
  have hr : 0 < r := hp.geometry.2.2.1
  have h₀ : 0 < amount G^2+amount I^2 := by
    by_cases hg : G = 0
    · have hi : I ≠ 0 := by
        intro hi
        rw [hg,hi,map_zero] at he
        exact hX (he.eq_zero hp).1
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (amount_pos hr hi))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (amount_pos hr hg)) (sq_nonneg _)
  let c := (Real.sqrt (amount G^2+amount I^2))⁻¹
  have hi : c^2 * (amount G^2+amount I^2) = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt h₀.le,inv_mul_cancel₀ h₀.ne']
  refine ⟨ν,c • G,c • I,c • X,c • Y,by rw [map_smul,map_smul];exact he.smul _,?_,?_⟩
  · simp only [amount_sq hr,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hi ⊢
    linarith only [hi]
  simp only [harmonicCost,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  unfold harmonicCost at hc
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg c)]

theorem form_floor (hp : Model (κ.problem R r β θ M η))
    (hZ : ∀ᵐ ξ ∂dx (segment r R), Z ξ = 6*A ξ*(X ξ^2+Y ξ^2))
    (hI : amount G^2+amount I^2 = 1) (hcost : harmonicCost D G I X Y ≤ 0) :
    1 ≤ 2*r*⟪Z,B⟫_ℝ := by
  have hr : 0 < r := hp.geometry.2.2.1
  have hβ : 0 < β := hp.beta_pos
  rw [harmonicCost,weight_sum D hZ] at hcost
  rw [amount_sq hr,amount_sq hr] at hI
  have h := mul_nonneg hβ.le (add_nonneg (sq_nonneg ‖observe (segment r R) X‖)
    (sq_nonneg ‖observe (segment r R) Y‖))
  linarith only [hI,mul_le_mul_of_nonneg_left hcost hr.le,mul_nonneg hr.le h]

theorem strict_zero (hp : Model (κ.problem R r β θ M η))
    (hw : 0 ∈ wells (κ.problem R r β θ M η)) :
    StrictFrequency (κ.problem R r β θ M η) 0 := by
  obtain ⟨F,B,ht⟩ := hp.triple hw
  obtain ⟨D⟩ := ht.linearized hp
  by_contra hf
  obtain ⟨ν,G,I,X,Y,_,hi,hc⟩ := failed_scaled hp ht D hf
  have h := form_floor (Z := 0) hp (by
    filter_upwards [Lp.coeFn_zero ℝ 2 (dx (segment r R))] with ξ h
    simp only [h,Pi.zero_apply,mul_zero,zero_mul]) hi hc
  simp at h
  exact one_pos.not_ge h

theorem Kernels.curvature_floor (hp : Model (κ.problem R r β θ M η))
    (ht : Triple (κ.problem R r β θ M η) A F B)
    (hη : 0 < η) (hd : 2*η < R-r) (hu : ContinuousOn u (Icc (-R) R))
    (hx : read J =ᵐ[dt (-R) R] u) (hj : Dirichlet J (D.Q J+Z))
    (hf : 1 ≤ 2*r*⟪Z,B⟫_ℝ) :
    1+2*r*β*⟪observe (segment r R) A,observe (segment r R) J⟫_ℝ ≤ κ.reward R η θ M u := by
  have h := scaled_source hp hη hd hu hx A
  rw [second_source hp ht hj] at h
  linarith only [h,hf]

end HeatSelection.Cubic
