module

public import HeatProof.CubicHarmonic

/-!
# Exact divided difference of two distinct stationary minima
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

theorem secant_source (hp : Model (κ.problem R r β θ M η))
    (ha : Steady (κ.problem R r β θ M η) A F) (hy : Steady (κ.problem R r β θ M η) Y I)
    (D : Linearized (κ.problem R r β θ M η) A B) (hd : 0 < d)
    (hz : ∀ᵐ ξ ∂dx (segment r R),
      Z ξ = 2*(2*A ξ+Y ξ)*((d⁻¹ • (Y-A) : H (segment r R)) ξ)^2) :
    Dirichlet (Y-A) (D.Q (Y-A) - (inject hp.geometry (I-F)-(d^2/2) • Z)) := by
  obtain ⟨l,f,hl,hf,h₁⟩ := (steady_iff_drift hp.geometry).mp ha
  obtain ⟨h,j,hh,hj,h₂⟩ := (steady_iff_drift hp.geometry).mp hy
  rw [map_sub (inject hp.geometry),h₁,h₂]
  have hZ : (d^2/2) • Z = (j-f)-D.Q (Y-A) := by
    apply Lp.ext
    filter_upwards [hz,hf,hj,Lp.coeFn_smul (d^2/2) Z,Lp.coeFn_smul d⁻¹ (Y-A),
      Lp.coeFn_sub Y A,Lp.coeFn_sub j f,q_value D (Y-A),
      Lp.coeFn_sub (j-f) (D.Q (Y-A))] with ξ hz hf hj ha hb hy h₁ hq h₂
    change f ξ = A ξ^3 at hf
    change j ξ = Y ξ^3 at hj
    simp only [ha,hb,hy,h₁,h₂,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hq,hz,hf,hj]
    field_simp
    ring
  rw [hZ]
  convert hh.sub hl using 1
  abel

theorem secant_floor (hp : Model (κ.problem R r β θ M η))
    (ht : Triple (κ.problem R r β θ M η) A F B)
    (hy : (Y,I) ∈ optima (κ.problem R r β θ M η))
    (D : Linearized (κ.problem R r β θ M η) A B)
    (hd : 0 < d) (he : d = amount (I-F))
    (hz : ∀ᵐ ξ ∂dx (segment r R),
      Z ξ = 2*(2*A ξ+Y ξ)*((d⁻¹ • (Y-A) : H (segment r R)) ξ)^2) :
    1 ≤ 2*r*⟪Z,B⟫_ℝ := by
  have hr : 0 < r := hp.geometry.2.2.1
  have h := D.green (secant_source hp ht.1.1 hy.1 D hd hz) (adjoint_graph hp ht D)
  dsimp only at h
  rw [inner_sub_left (inject hp.geometry (I-F)),inject_inner,← neg_eq_iff_eq_neg.mpr (ht.feedback hp),
    inner_neg_right,real_inner_smul_left,real_inner_comm (sourceField hp A),real_inner_comm F] at h
  have hi := hp.running_change Y A F I
  rw [(mem_optima_iff hp).mp hy |>.2,(mem_optima_iff hp).mp ht.1 |>.2,h] at hi
  have hj := mul_nonneg (half_pos hp.beta_pos).le (sq_nonneg ‖observe (segment r R) (Y-A)‖)
  have h₁ : ‖I-F‖^2 ≤ d^2*⟪Z,B⟫_ℝ := by linarith only [hi,hj]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  rw [mul_one,mul_comm (d^2),mul_assoc (2*r),mul_comm ⟪Z,B⟫_ℝ]
  have h₂ : d^2 = 2*r*‖I-F‖^2 := by rw [he,amount_sq hr]
  exact h₂.le.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

end HeatSelection.Cubic
