module

public import HeatProof.PointLoad

/-!
# Equality of solutions with matching Dirichlet values on the half interval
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
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}
variable {i : Side} {d₁ d₂ : Side → ℝ → ℝ} {g₁ g₂ : ℕ → ℝ → ℝ}

theorem Equation.flat (he : Equation 0 R u v f) (hR : 0 < R)
    (hu : ∀ t ∈ Icc 0 R, u t = 0) (hf : ∀ t ∈ Icc 0 R, f t = 0) :
    ∀ t ∈ Icc 0 R, v t = 0 := by
  have hv (t) (ht : t ∈ Icc 0 R) : v t = v 0 := by
    rw [he.second.2 t ht,integral_eq_zero_of_ae]
    · simp
    filter_upwards [dt_ae_closed 0 t] with x hx using hf x ⟨hx.1,hx.2.trans ht.2⟩
  have h := he.first.change hR.le
  rw [hu R (right_mem_Icc.mpr hR.le),hu 0 (left_mem_Icc.mpr hR.le),
    integral_congr_ae (show v =ᵐ[dt 0 R] fun _ => v 0 from (dt_ae_closed _ _).mono hv),
    integral_const,dt_univ hR.le,sub_zero,smul_eq_mul,sub_zero] at h
  exact fun _ ht => (hv _ ht).trans ((mul_eq_zero.mp h).resolve_left hR.ne')

theorem Equation.vanish (he : Equation 0 R u v f) (hR : 0 < R)
    (h₀ : u 0 = 0) (h₁ : u R = 0)
    (hf : ∀ t ∈ Icc 0 R, 0 ≤ u t*f t) :
    ∀ t ∈ Icc 0 R, u t = 0 := by
  have hm := increasing (he.first.prod he.second hR.le) ((dt_ae_closed _ _).mono fun t ht =>
    add_nonneg (mul_self_nonneg _) (hf t ht))
  have hn := increasing (he.first.prod he.first hR.le) (by
    filter_upwards [dt_ae_closed 0 R] with t ht
    have h := hm (left_mem_Icc.mpr hR.le) ht ht.1
    dsimp at h
    rw [h₀,zero_mul] at h
    exact add_nonneg (by rw [mul_comm];exact h) h)
  intro t ht
  have h := hn ht (right_mem_Icc.mpr hR.le) ht.2
  dsimp at h
  rw [h₁,zero_mul] at h
  exact eq_zero_of_mul_self_eq_zero (le_antisymm h (mul_self_nonneg _))

theorem Equation.same (he : Equation 0 R u v f) (he' : Equation 0 R w h j)
    (hR : 0 < R) (h₀ : u 0 = w 0) (h₁ : u R = w R)
    (hf : ∀ t ∈ Icc 0 R, 0 ≤ (u t-w t)*(f t-j t))
    (hj : ∀ t ∈ Icc 0 R, u t = w t → f t = j t) :
    EqOn u w (Icc 0 R) ∧ EqOn v h (Icc 0 R) := by
  have hu := (he.sub he').vanish hR (sub_eq_zero.mpr h₀) (sub_eq_zero.mpr h₁) hf
  have hv := (he.sub he').flat hR hu (fun t ht =>
    sub_eq_zero.mpr (hj t ht (sub_eq_zero.mp (hu t ht))))
  exact ⟨fun _ ht => sub_eq_zero.mp (hu _ ht),fun _ ht => sub_eq_zero.mp (hv _ ht)⟩

end HeatSelection.Cubic
