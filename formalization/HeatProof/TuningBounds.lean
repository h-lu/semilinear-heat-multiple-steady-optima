module

public import HeatProof.ProfileReading

/-!
# Separation of nonzero minimizing controls from the origin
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

structure TuningBounds (κ : Kernels) (R T K : ℝ) : Prop where
  pos : 0 < K
  top : 1 ≤ T
  bound : ∀ ⦃r M η θ : ℝ⦄ ⦃X : H (segment r R)⦄ ⦃F : U (segment r R)⦄
    ⦃u v : ℝ → ℝ⦄, Regime R r M η → |θ| ≤ T → Profile X F u v →
    |κ.reward R η θ M u| ≤ K*(|θ|+η)*level F^3

theorem tuning_bounds (κ : Kernels) (hR : 0 < R) (hT : 1 ≤ T) :
    ∃ K, TuningBounds κ R T K := by
  obtain ⟨K,hK,h⟩ := κ.uniform_steady hR T
  exact ⟨K,hK,hT,h⟩

theorem TuningBounds.award (h : TuningBounds κ R T K)
    (hr : Regime R r M η) (hθ : θ ∈ Icc 0 T) (ha : Profile A F u v) :
    |κ.reward R η θ M u| ≤ K*(T+1)*level F^3 := by
  have hk := h.pos
  have hl := level_nonneg F
  have ht := (abs_of_nonneg hθ.1).le.trans hθ.2
  exact (h.bound hr ht ha).trans (by have hh := hr.narrow;gcongr)

theorem TuningBounds.effort (h : TuningBounds κ R T K) (hβ : 0 < β)
    (hr : Regime R r M η) (hθ : θ ∈ Icc 0 T)
    (ha : Steady (κ.problem R r β θ M η) A F)
    (hc : scaled (κ.problem R r β θ M η) A F ≤ 0) :
    amount F^2 ≤ 2*K*(θ+η)*level F^3 ∧ amount F^2 ≤ 2*K*(T+1)*level F^3 := by
  have hp := κ.model hr.geom hβ θ M η
  obtain ⟨u,v,hu⟩ := steady_profile hp ha
  rw [Kernels.scaled_eq hp hr.layer hr.inside hu.continuous hu.value] at hc
  have ht := (abs_of_nonneg hθ.1).le.trans hθ.2
  have hb := (le_abs_self _).trans (h.bound hr ht hu)
  rw [abs_of_nonneg hθ.1] at hb
  have hd := (le_abs_self _).trans (h.award hr hθ hu)
  have hm := mul_nonneg (mul_nonneg hr.radius.le hβ.le) (sq_nonneg ‖observe (segment r R) A‖)
  constructor <;> linarith only [hc,hb,hd,hm]

theorem TuningBounds.separation (h : TuningBounds κ R T K) (hβ : 0 < β)
    (hr : Regime R r M η) (hθ : θ ∈ Icc 0 T)
    (ha : Steady (κ.problem R r β θ M η) A F)
    (hc : scaled (κ.problem R r β θ M η) A F ≤ 0) (hne : F ≠ 0) :
    1 ≤ 2*K*(θ+η) ∧ 1 ≤ 2*K*(T+1)*amount F ∧ amount F ≤ √(2*K*(T+1)) := by
  obtain ⟨h₁,h₂⟩ := h.effort hβ hr hθ ha hc
  have hh := amount_pos hr.radius hne
  have hn := sq_pos_of_pos hh
  have ht := hθ.1.trans hθ.2
  have hθ' := hθ.1
  have hk := h.pos
  have he := hr.layer
  have hl := level_nonneg F
  have hl' : level F ≤ amount F := min_le_left _ _
  have h₃ := (pow_le_pow_left₀ hl hl' 2)
  have h₄ : level F^3 ≤ amount F^2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) (level_le _)).trans h₃
  refine ⟨?_,?_,Real.le_sqrt_of_sq_le (h₂.trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl (level_le _))))⟩
  · apply le_of_mul_le_mul_right _ hn
    rw [one_mul]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  apply le_of_mul_le_mul_right _ hn
  rw [one_mul,mul_assoc (2*K*(T+1)),← pow_succ']
  exact h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' _) (by positivity))

end HeatSelection.Cubic
