module

public import HeatProof.WaveTrace

/-!
# All-frequency limiting boundary conditions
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

theorem frequency_subseq (τ : ℕ → ℝ) :
    (∃ ν, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (τ ∘ σ) atTop (𝓝 ν)) ∨
    Tendsto (fun n => |τ n|) atTop atTop := by
  by_cases h : Tendsto (fun n => |τ n|) atTop atTop
  · exact Or.inr h
  rw [tendsto_atTop] at h
  obtain ⟨K,hK⟩ := not_forall.mp h
  have hf : ∃ᶠ n in atTop, τ n ∈ Icc (-K) K :=
    (show ∃ᶠ n in atTop, ¬ K ≤ |τ n| from not_eventually.mp hK).mono
      fun _ hn => abs_le.mp (le_of_not_ge hn)
  obtain ⟨ν,_,σ,hσ,hl⟩ := isCompact_Icc.isSeqCompact.subseq_of_frequently_in hf
  exact Or.inl ⟨ν,σ,hσ,hl⟩

structure WaveLimit (R ν : ℝ) (Q x y v w : ℝ → ℝ) : Prop where
  symmX : Reflected R x
  symmY : Reflected R y
  osc : Oscillation R ν (plus R Q) (plus R x) (plus R y) v w
  size : 4*(v R^2+w R^2) ≤ 1

theorem wave_finite (hr : Tendsto ρ atTop (𝓝 0))
    (he : ∀ n, Wave (G₁ n) (G₂ n) (τ n) (QQ n) (U₁ n) (U₂ n) (V₁ n) (V₂ n))
    (hx : FieldLimit (-R) R U₁ x) (hy : FieldLimit (-R) R U₂ y)
    (hq : FieldLimit (-R) R QQ Q) (hs : Reflected R Q)
    (hν : Tendsto τ atTop (𝓝 ν))
    (h₁ : Tendsto (fun n => mass (G₁ n)) atTop (𝓝 a))
    (h₂ : Tendsto (fun n => mass (G₂ n)) atTop (𝓝 b))
    (hb : a^2+b^2 ≤ 1) :
    ∃ v w, WaveLimit R ν Q x y v w ∧ TraceLimit R V₁ (v 0) ∧ TraceLimit R V₂ (w 0) := by
  have hR := (he 0).real.positive
  have hn := FieldLimit.scale (-R) R hν
  obtain ⟨d₁,hd,h₃⟩ := point_load hr (fun n => (he n).real) hx
    ((hq.mul hx).sub (hn.mul hy)) h₁
  obtain ⟨d₂,hj,h₄⟩ := point_load hr (fun n => (he n).imag) hy
    ((hq.mul hy).add (hn.mul hx)) h₂
  have hp (t) (ht : t ∈ Icc 0 R) : 0 ≤ plus R Q t :=
    ge_of_tendsto (hq.atPoint _ (Side.right.mem ht)) (Eventually.of_forall fun n =>
      (he n).positive _ (Side.right.mem ht))
  obtain ⟨⟨hX,hV⟩,hY,hW⟩ := hd.wave hj h₃ h₄ hR hs hp
  refine ⟨_,_,⟨hX.symm,hY.symm,⟨hX.eqn,hY.eqn,hX.wall,hY.wall,hp⟩,?_⟩,hV,hW⟩
  rw [← hX.flux,← hY.flux] at hb
  linarith only [hb]

end HeatSelection.Cubic
