module

public import HeatProof.NormalizedWave

/-!
# A common compactness theorem for the frequency and secant obstructions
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

theorem wave_subseq (hr : Tendsto ρ atTop (𝓝 0))
    (he : ∀ n, Wave (G₁ n) (G₂ n) (τ n) (QQ n) (U₁ n) (U₂ n) (V₁ n) (V₂ n))
    (hq : FieldLimit (-R) R QQ Q) (hs : Reflected R Q)
    (hb : ∀ n, amount (G₁ n)^2+amount (G₂ n)^2 = 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ ν x y v w, WaveLimit R ν Q x y v w ∧
      FieldLimit (-R) R (U₁ ∘ σ) x ∧ FieldLimit (-R) R (U₂ ∘ σ) y ∧
      TraceLimit R (V₁ ∘ σ) (v 0) ∧ TraceLimit R (V₂ ∘ σ) (w 0) := by
  have hR := (he 0).real.positive
  have hc n := (he n).fields (amount_pair (hb n)).2.2
  obtain ⟨x,σ,hσ,hx⟩ := field_subseq hR (fun n => (hc n).1)
  obtain ⟨y,ι,hι,hy⟩ := field_subseq hR (fun n => (hc (σ n)).2)
  have hi := hσ.comp hι
  rcases frequency_subseq (τ ∘ σ ∘ ι) with ⟨ν,α,hα,hν⟩|hν
  · have hj := hi.comp hα
    obtain ⟨γ,hγ,v,w,hw,h₁,h₂⟩ := normalized_finite (hr.comp hj.tendsto_atTop)
      (fun n => he (σ (ι (α n)))) (hx.subseq (hι.comp hα)) (hy.subseq hα)
      (hq.subseq hj) hs hν (fun n => hb _)
    exact ⟨_,hj.comp hγ,ν,x,y,v,w,hw,hx.subseq ((hι.comp hα).comp hγ),
      hy.subseq (hα.comp hγ),h₁,h₂⟩
  have hr' := hr.comp hi.tendsto_atTop
  have hx' := hx.subseq hι
  have hz := Wave.escape hν (fun n => he (σ (ι n))) (fun n =>
    (amount_pair (hb _)).2.2) hx' hy
  have ht := Wave.escape_slopes hr' (fun n => he (σ (ι n))) hx' hy hz
  refine ⟨_,hi,0,0,0,0,0,⟨fun _ _ => rfl,fun _ _ => rfl,?_,by norm_num⟩,
    hx'.change (fun _ h => (hz _ h).1),hy.change (fun _ h => (hz _ h).2),ht⟩
  have h₀ : Primitive 0 R (fun _ => (0:ℝ)) (fun _ => 0) :=
    ⟨integrable_const _,fun _ _ => by simp⟩
  refine ⟨⟨h₀,h₀.congr (Eventually.of_forall fun t => by simp [plus])⟩,
    ⟨h₀,h₀.congr (Eventually.of_forall fun t => by simp [plus])⟩,rfl,rfl,?_⟩
  intro t ht
  exact ge_of_tendsto (hq.atPoint _ (Side.right.mem ht)) (Eventually.of_forall fun n =>
      (he n).positive _ (Side.right.mem ht))

end HeatSelection.Cubic
