module

public import HeatProof.TuneWells

/-!
# Vanishing contribution of the unshifted exterior observation after rescaling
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
variable {G₁ G₂ : ∀ n, U (segment (ρ n) R)} {QQ : ℕ → ℝ → ℝ}
variable {T : ℝ} {εₙ μ Θ : ℕ → ℝ} {A₁ A₂ : Side → ℕ → ℝ} {θ₀ : ℝ}
variable {X₁ X₂ : ∀ n, H (segment (ρ n) R)}

theorem read_norm_le (hR : 0 < R) (ha : read A =ᵐ[dt (-R) R] u)
    (h : ∀ t ∈ Icc (-R) R, |u t| ≤ C) : ‖A‖^2 ≤ 2*R*C^2 := by
  rw [← real_inner_self_eq_norm_sq,read_inner]
  have hi := integral_mono_ae ((read_mem A).integrable_mul (read_mem A))
    (integrable_const (C^2)) (by
      filter_upwards [dt_ae_closed (-R) R,ha] with x hx he
      change read A x * read A x ≤ C^2
      rw [he,← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h _ hx) _)
  rw [integral_const,dt_univ (neg_le_self hR.le),smul_eq_mul,show R- -R=2*R by ring] at hi
  exact hi

theorem FieldLimit.obs_norm (hR : 0 < R) (hu : FieldLimit (-R) R U₁ u)
    (ha : ∀ n, read (X₁ n) =ᵐ[dt (-R) R] U₁ n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ‖observe (segment (ρ n) R) (X₁ n)‖ ≤ K := by
  obtain ⟨C,hC,h⟩ := hu.bound
  exact ⟨_,Real.sqrt_nonneg _,fun n => (observe_le _).trans
    (Real.le_sqrt_of_sq_le (read_norm_le hR (ha n) (h n)))⟩

theorem obs_vanish (hr : Tendsto ρ atTop (𝓝 0)) (hR : 0 < R)
    (hu : FieldLimit (-R) R U₁ u) (hv : FieldLimit (-R) R U₂ v)
    (ha : ∀ n, read (X₁ n) =ᵐ[dt (-R) R] U₁ n)
    (hb : ∀ n, read (X₂ n) =ᵐ[dt (-R) R] U₂ n) (k : ℝ) :
    Tendsto (fun n => ρ n*k*⟪observe (segment (ρ n) R) (X₁ n),
      observe (segment (ρ n) R) (X₂ n)⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨A,hA,h₁⟩ := hu.obs_norm hR ha
  obtain ⟨B,hB,h₂⟩ := hv.obs_norm hR hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hi := ((hr.mul_const k).abs).mul_const (A*B)
  rw [zero_mul,abs_zero,zero_mul] at hi
  apply squeeze_zero (fun n => abs_nonneg _) _ hi
  intro n
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h₁ n) (h₂ n) (norm_nonneg _) hA)) (abs_nonneg _)

theorem square_vanish (hr : Tendsto ρ atTop (𝓝 0)) (hR : 0 < R)
    (hu : FieldLimit (-R) R U₁ u) (ha : ∀ n, read (X₁ n) =ᵐ[dt (-R) R] U₁ n) (β : ℝ) :
    Tendsto (fun n => ρ n*β*‖observe (segment (ρ n) R) (X₁ n)‖^2) atTop (𝓝 0) := by
  simpa only [real_inner_self_eq_norm_sq] using obs_vanish hr hR hu hu ha ha β

end HeatSelection.Cubic
