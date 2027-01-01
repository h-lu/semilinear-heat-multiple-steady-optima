module

public import HeatProof.TuningSet

/-!
# Approach to the greatest parameter retaining zero as a minimizer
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

theorem TuningBounds.low (hb : TuningBounds κ R T K)
    (hr : Regime R r M η) (ha : Profile A F u v) :
    |κ.low R η u| ≤ 2*K*(T+1) := by
  have h₁ := hb.award hr (show (1:ℝ) ∈ Icc 0 T from ⟨zero_le_one,hb.top⟩) ha
  have h₀ := hb.award hr (left_mem_Icc.mpr (zero_le_one.trans hb.top)) ha
  have hk := hb.pos
  have ht := hb.top
  have h := mul_le_of_le_one_right (show 0 ≤ K*(T+1) by
    have := zero_le_one.trans ht;positivity)
    (pow_le_one₀ (n := 3) (level_nonneg F) (level_le F))
  unfold Kernels.reward at h₁ h₀
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₀).1,(abs_le.mp h₀).2,h]

theorem TuningBounds.edge (hb : TuningBounds κ R T K) (hβ : 0 < β)
    (hr : Regime R r M η) (hη : 2*K*η < 1) (ht : T ∉ zeroSet κ R r β M η) :
    ∃ θ, θ ∈ Icc 0 T ∧ θ ∈ zeroSet κ R r β M η ∧
      ∃ Θ : ℕ → ℝ, Tendsto Θ atTop (𝓝 θ) ∧
        ∀ n, θ ≤ Θ n ∧ Θ n ∈ Icc 0 T ∧ Θ n ∉ zeroSet κ R r β M η := by
  obtain ⟨θ,hθ,hm⟩ := (isCompact_Icc.inter_right (zeroSet_closed κ hβ hr)).exists_isGreatest
    (show (Icc 0 T ∩ zeroSet κ R r β M η).Nonempty from
      ⟨0,left_mem_Icc.mpr (zero_le_one.trans hb.top),hb.start hβ hr hη⟩)
  have hd := sub_pos.mpr (lt_of_le_of_ne hθ.1.2 (fun e => ht (e ▸ hθ.2)))
  let Θ (n : ℕ) := θ+(T-θ)*(1/((n:ℝ)+1))
  refine ⟨θ,hθ.1,hθ.2,Θ,?_,?_⟩
  · simpa only [mul_zero,add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T-θ)).const_add θ
  intro n
  have h₁ : θ < Θ n := lt_add_of_pos_right _ (by positivity)
  have h₂ : Θ n ≤ T := by
    have hh : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)];simp
    unfold Θ
    linarith only [mul_le_mul_of_nonneg_left hh hd.le]
  have h₃ := show Θ n ∈ Icc 0 T from ⟨hθ.1.1.trans h₁.le,h₂⟩
  exact ⟨h₁.le,h₃,fun h => h₁.not_ge (hm ⟨h₃,h⟩)⟩

end HeatSelection.Cubic
