module

public import HeatProof.VanishingObservation

/-!
# Actual stationary solutions have the cubic point-source limit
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

theorem profile_subseq (hs : Shrinking R ρ μ εₙ)
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (hb : ∀ n, amount (G₁ n) ≤ C)
    (hm : Tendsto (fun n => mass (G₁ n)) atTop (𝓝 a)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u v, FieldLimit (-R) R (U₁ ∘ σ) u ∧
      PointData R a u (fun t => u t^3) v ∧ TraceLimit R (V₁ ∘ σ) (v 0) := by
  have hR := (hs.valid 0).outer
  obtain ⟨u,σ,hσ,hu⟩ := field_subseq hR (fun n => (hp n).le (hb n))
  obtain ⟨D,hD,hV⟩ := point_load (hs.subseq hσ).radius
    (fun n => (hp (σ n)).toLine) hu (hu.pow 3) (hm.comp hσ.tendsto_atTop)
  exact ⟨σ,hσ,u,_,hu,hD.steady hV hR⟩

theorem Regime.divide (h : Regime R r M η) (ht : 1 ≤ T) :
    Regime R r (M/T) η := by
  have ht' := zero_lt_one.trans_le ht
  refine ⟨h.radius,h.small,h.layer,h.fit,?_⟩
  rw [abs_div,abs_of_pos ht',div_mul_eq_mul_div,div_le_iff₀ ht',one_mul]
  exact h.gain.trans ht

theorem Shrinking.divide (h : Shrinking R ρ μ εₙ) (ht : ∀ n, 1 ≤ Θ n) :
    Shrinking R ρ (fun n => μ n/Θ n) εₙ :=
  ⟨fun n => (h.valid n).divide (ht n),h.radius,h.layer⟩

theorem Kernels.divide (κ : Kernels) (R η M : ℝ) (u : ℝ → ℝ) (ht : 0 < T) :
    κ.reward R η 1 (M/T) u = κ.reward R η T M u/T := by
  unfold reward
  field_simp

theorem zeroSet_unit (hβ : 0 < β) (h : Regime R r M η) (ht : 1 ≤ T)
    (hz : T ∈ zeroSet κ R r β M η) (ha : Steady (κ.problem R r β T M η) A (unitInput r R))
    (hu : Profile A (unitInput r R) u v) :
    κ.reward R η 1 (M/T) u ≤ (1/2+r*β*‖observe (segment r R) A‖^2)/T := by
  have hc := (zeroSet_iff hβ h).mp hz A _ ha
  rw [Kernels.scaled_eq (κ.model h.geom hβ T M η) h.layer h.inside hu.continuous hu.value,
    amount_unit h.radius,one_pow,sub_nonneg] at hc
  rw [Kernels.divide _ _ _ _ _ (zero_lt_one.trans_le ht)]
  exact div_le_div_of_nonneg_right hc (zero_le_one.trans ht)

end HeatSelection.Cubic
