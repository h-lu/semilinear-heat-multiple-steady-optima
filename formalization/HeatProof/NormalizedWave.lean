module

public import HeatProof.WaveLimit

/-!
# Compactness alternatives for normalized input pairs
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

theorem amount_pair (h : amount G^2+amount I^2 = 1) :
    amount G ≤ 1 ∧ amount I ≤ 1 ∧ amount G+amount I ≤ 2 := by
  have hg : amount G ≤ 1 := by nlinarith [sq_nonneg (amount I)]
  have hi : amount I ≤ 1 := by nlinarith [sq_nonneg (amount G)]
  exact ⟨hg,hi,by linarith⟩

theorem input_subseq (hr : ∀ n, 0 < ρ n) (h : ∀ n, amount (G₁ n) ≤ C) :
    ∃ a, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => mass (G₁ (σ n))) atTop (𝓝 a) := by
  obtain ⟨a,_,σ,hσ,ha⟩ := isCompact_Icc.tendsto_subseq (x := fun n => mass (G₁ n))
    (fun n => abs_le.mp ((mass_le (hr n) _).trans (h n)))
  exact ⟨a,σ,hσ,ha⟩

theorem normalized_finite (hr : Tendsto ρ atTop (𝓝 0))
    (he : ∀ n, Wave (G₁ n) (G₂ n) (τ n) (QQ n) (U₁ n) (U₂ n) (V₁ n) (V₂ n))
    (hx : FieldLimit (-R) R U₁ x) (hy : FieldLimit (-R) R U₂ y)
    (hq : FieldLimit (-R) R QQ Q) (hs : Reflected R Q)
    (hν : Tendsto τ atTop (𝓝 ν))
    (hb : ∀ n, amount (G₁ n)^2+amount (G₂ n)^2 = 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v w, WaveLimit R ν Q x y v w ∧
      TraceLimit R (V₁ ∘ σ) (v 0) ∧ TraceLimit R (V₂ ∘ σ) (w 0) := by
  have hr' (n) : 0 < ρ n := (he n).real.geom.2.2.1
  obtain ⟨a,σ,hσ,ha⟩ := input_subseq hr' (fun n => (amount_pair (hb n)).1)
  obtain ⟨b,ι,hι,hb'⟩ := input_subseq (fun n => hr' (σ n)) (fun n => (amount_pair (hb (σ n))).2.1)
  have hi := hσ.comp hι
  have h₁ := ha.comp hι.tendsto_atTop
  refine ⟨_,hi,wave_finite (hr.comp hi.tendsto_atTop) (fun n => he (σ (ι n)))
    (hx.subseq hi) (hy.subseq hi) (hq.subseq hi) hs
    (hν.comp hi.tendsto_atTop) h₁ hb' ?_⟩
  apply le_of_tendsto ((h₁.pow 2).add (hb'.pow 2))
  refine Eventually.of_forall fun n => ?_
  let k := σ (ι n)
  have hsq (F : U (segment (ρ k) R)) : mass F^2 ≤ amount F^2 := by
    rw [← sq_abs (mass F)]
    exact pow_le_pow_left₀ (abs_nonneg _) (mass_le (hr' k) F) _
  exact (add_le_add (hsq (G₁ k)) (hsq (G₂ k))).trans_eq (hb k)

theorem FieldLimit.change (hu : FieldLimit a b U₁ u) (he : EqOn u v (Icc a b)) :
    FieldLimit a b U₁ v :=
  ⟨hu.regular,hu.cont.congr he.symm,hu.bound,fun t ht => (he ht) ▸ hu.atPoint t ht⟩

end HeatSelection.Cubic
