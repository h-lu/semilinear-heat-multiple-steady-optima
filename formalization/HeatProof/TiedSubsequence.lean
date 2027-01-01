module

public import HeatProof.TiedLimit

/-!
# Compactness of fields and wall slopes at a nonzero tie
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

theorem tied_subseq (hβ : 0 < β) (hs : Shrinking R ρ μ εₙ)
    (hb : TuningBounds κ R T K) (hi : ∀ n, Θ n ∈ Icc 0 T) (ht : Tendsto Θ atTop (𝓝 θ))
    (ho : ∀ n, Tied κ β (Θ n) (μ n) (εₙ n) (X₁ n) (G₁ n))
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u v, Shape R θ u v ∧
      FieldLimit (-R) R (U₁ ∘ σ) u ∧ TraceLimit R (V₁ ∘ σ) (v 0) := by
  have h n := (ho n).bounds hβ hb (hs.valid n) (hi n)
  obtain ⟨c,hc,σ,hσ,he⟩ := isCompact_Icc.tendsto_subseq (x := fun n => amount (G₁ n))
    (fun n => show amount (G₁ n) ∈ Icc 0 (√(2*K*(T+1))) from
      ⟨amount_nonneg _,(h n).2⟩)
  have h₀ : 0 < c := by
    have hh := ge_of_tendsto (he.const_mul (2*K*(T+1)))
      (Eventually.of_forall fun n => (h (σ n)).1)
    exact lt_of_le_of_ne hc.1 (by intro hn;rw [← hn,mul_zero] at hh;exact zero_lt_one.not_ge hh)
  obtain ⟨a,ι,hι,hm⟩ := input_subseq (fun n => (hs.valid (σ n)).radius)
    (fun n => (h (σ n)).2)
  have h₁ := hσ.comp hι
  obtain ⟨γ,hγ,u,v,hu,hd,hv⟩ := profile_subseq (hs.subseq h₁)
    (fun n => hp (σ (ι n))) (fun n => (h (σ (ι n))).2) hm
  have h₂ := h₁.comp hγ
  have hθ := ge_of_tendsto ht (Eventually.of_forall fun n => (hi n).1)
  have hl := limit_of_tied hβ (hs.subseq h₂) (fun n => ho (σ (ι (γ n))))
    (fun n => hp (σ (ι (γ n)))) (ht.comp h₂.tendsto_atTop) hθ hu hv hd
    (fun n => (h (σ (ι (γ n)))).2) (hm.comp hγ.tendsto_atTop)
    (he.comp (hι.comp hγ).tendsto_atTop) h₀
  exact ⟨_,h₂,u,v,⟨hd.symm,hl⟩,hu,hv⟩

theorem two_tied_subseq (hβ : 0 < β) (hs : Shrinking R ρ μ εₙ)
    (hb : TuningBounds κ R T K) (hi : ∀ n, Θ n ∈ Icc 0 T) (ht : Tendsto Θ atTop (𝓝 θ))
    (ho : ∀ n, Tied κ β (Θ n) (μ n) (εₙ n) (X₁ n) (G₁ n))
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (ho' : ∀ n, Tied κ β (Θ n) (μ n) (εₙ n) (X₂ n) (G₂ n))
    (hp' : ∀ n, Profile (X₂ n) (G₂ n) (U₂ n) (V₂ n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u v, Shape R θ u v ∧
      FieldLimit (-R) R (U₁ ∘ σ) u ∧ TraceLimit R (V₁ ∘ σ) (v 0) ∧
      FieldLimit (-R) R (U₂ ∘ σ) u ∧ TraceLimit R (V₂ ∘ σ) (v 0) := by
  obtain ⟨σ,hσ,u,v,ha,hu,hv⟩ := tied_subseq hβ hs hb hi ht ho hp
  obtain ⟨ι,hι,w,p,ha',hw,hp'⟩ := tied_subseq hβ (hs.subseq hσ) hb
    (fun n => hi (σ n)) (ht.comp hσ.tendsto_atTop) (fun n => ho' (σ n)) (fun n => hp' (σ n))
  obtain ⟨he,h₁⟩ := ha'.unique ha (hs.valid 0).outer
  rw [he] at hp'
  exact ⟨_,hσ.comp hι,u,v,ha,hu.subseq hι,hv.subseq hι,hw.change h₁,hp'⟩

end HeatSelection.Cubic
