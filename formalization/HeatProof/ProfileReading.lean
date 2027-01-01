module

public import HeatProof.ProfileBounds

/-!
# Steady measurement estimates for all distributed inputs and the limiting identity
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

theorem profile_collar {α : Type} {ρ : α → ℝ} {X : ∀ n, H (segment (ρ n) R)}
    {G : ∀ n, U (segment (ρ n) R)} {U V : α → ℝ → ℝ}
    (hR : 0 < R) (hsmall : ∀ n, ρ n ≤ R/2) (hp : ∀ n, Profile (X n) (G n) (U n) (V n)) :
    TwoSides R (width R) U (fun i n => inward i R (V n) 0)
      (fun i n => inward i R (V n) 0^3) (fun n => level (G n)^3) := by
  intro i
  refine steady_collar (width_pos hR) (width_one R) (fun n => (hp n).width_arc (hsmall n) i)
    (level_coeff G) (envelope_pos hR).le (fun n t ht => ?_)
  rw [abs_of_nonneg (level_nonneg _)]
  exact (hp n).on_face (hsmall n) i ht

structure SampleState (R : ℝ) where
  r : ℝ
  small : r ≤ R/2
  state : H (segment r R)
  input : U (segment r R)
  y : ℝ → ℝ
  v : ℝ → ℝ
  profile : Profile state input y v

theorem Kernels.uniform_steady (κ : Kernels) (hR : 0 < R) (T : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃r M η θ : ℝ⦄ ⦃X : H (segment r R)⦄ ⦃F : U (segment r R)⦄
      ⦃u v : ℝ → ℝ⦄, Regime R r M η → |θ| ≤ T → Profile X F u v →
      |κ.reward R η θ M u| ≤ K*(|θ|+η)*level F^3 := by
  have h := profile_collar hR (fun j : SampleState R => j.small) (fun j => j.profile)
  obtain ⟨K,hK,h'⟩ := h.read κ T (width_le hR) (fun j => j.profile.continuous)
  have he := envelope_pos hR
  have hd := width_pos hR
  let C := envelope R/width R
  have hC : 0 < C := div_pos he hd
  refine ⟨K+C^3,by positivity,?_⟩
  intro r M η θ X F u v hr ht ha
  have h₁ := h' ⟨r,hr.small,X,F,u,v,ha⟩ ht hr.layer hr.narrow hr.fit hr.gain
  have hl := level_nonneg F
  dsimp only at h₁
  rw [abs_of_nonneg (pow_nonneg hl _)] at h₁
  have hb (i : Side) : |inward i R v 0^3| ≤ C^3*level F^3 := by
    rw [abs_pow,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha.wall hr.small i) _
  have h₂ : |θ*((inward .right R v 0^3+inward .left R v 0^3)/2)| ≤
      |θ| * (C^3*level F^3) := by
    rw [abs_mul,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [abs_add_le (inward .right R v 0^3) (inward .left R v 0^3),
        hb .right,hb .left]) (abs_nonneg _)
  have hη := hr.layer
  have hh := (abs_sub_abs_le_abs_sub _ _).trans h₁
  linarith only [hh,h₂,show 0 ≤ (C^3*η+K* |θ|)*level F^3 by positivity]

theorem Kernels.steady_limit (κ : Kernels) (hs : Shrinking R ρ μ εₙ)
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (ht : Tendsto Θ atTop (𝓝 θ)) (hv : TraceLimit R V₁ b) :
    Tendsto (fun n => κ.reward R (εₙ n) (Θ n) (μ n) (U₁ n)) atTop (𝓝 (θ*b^3)) :=
  (profile_collar (hs.valid 0).outer (fun n => (hs.valid n).small) hp).limit κ hs
    (fun n => (hp n).continuous) (cube_coeff G₁) ht (fun i => (hv i).pow _)

end HeatSelection.Cubic
