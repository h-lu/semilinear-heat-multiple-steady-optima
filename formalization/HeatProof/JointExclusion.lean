module

public import HeatProof.TrialExclusion

/-!
# A single range of radii and layer scales works for all normalized tests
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
variable {Y₁ Y₂ W₁ W₂ J₁ P₁ : ℕ → ℝ → ℝ} {mode : Bool}
    {D₁ : ∀ n, Trial κ β (Θ n) (μ n) (εₙ n) (X₁ n) (U₁ n) (U₂ n)}

def Bad (κ : Kernels) (R r β T M η : ℝ) (mode : Bool) :=
  ∃ θ ∈ Icc 0 T, ∃ (A Y : H (segment r R)) (F I : U (segment r R)) (u v w h : ℝ → ℝ),
    Tied κ β θ M η A F ∧ Tied κ β θ M η Y I ∧
    Profile A F u v ∧ Profile Y I w h ∧ ∃ L : Trial κ β θ M η A u w, L.Fits mode v h

theorem TuningBounds.exclude (hb : TuningBounds κ R T K) (hβ : 0 < β) (mode : Bool) :
    Jointly R (fun r M η => ¬Bad κ R r β T M η mode) := by
  by_contra hn
  obtain ⟨ρ,μ,ε,hs,h⟩ := joint_contra
    (L := fun _ r M η => ¬Bad κ R r β T M η mode) (R := R) (by
      rintro ⟨_,h⟩;exact hn h)
  choose Θ hθ X Y F I U V W H ho ho' hp hp' L hf using fun n => not_not.mp (h n)
  obtain ⟨θ,_,σ,hσ,ht⟩ := isCompact_Icc.tendsto_subseq hθ
  obtain ⟨ι,hι,u,v,he,hu,hv,hw,hl⟩ := two_tied_subseq hβ (hs.subseq hσ) hb
    (fun n => hθ (σ n)) ht (fun n => ho (σ n)) (fun n => hp (σ n))
    (fun n => ho' (σ n)) (fun n => hp' (σ n))
  exact no_trial (hs.subseq (hσ.comp hι)) (fun n => hp (σ (ι n))) (fun n => hp' (σ (ι n)))
    (D₁ := fun n => L (σ (ι n))) (fun n => hf (σ (ι n)))
    (ht.comp hι.tendsto_atTop) he hu hw hv hl

theorem TuningBounds.joint (hb : TuningBounds κ R T K) (hβ : 0 < β)
    (ht : Jointly R (fun r M η => T ∉ zeroSet κ R r β M η)) :
    Jointly R (fun r M η => ∃ θ ∈ Icc 0 T,
      (∃ (A : H (segment r R)) (F : U (segment r R)), Tied κ β θ M η A F) ∧
      ¬Bad κ R r β T M η true ∧ ¬Bad κ R r β T M η false) := by
  obtain ⟨a,ha,h⟩ := ht
  obtain ⟨b,hb',h₁⟩ := hb.exclude hβ true
  obtain ⟨c,hc,h₂⟩ := hb.exclude hβ false
  have hk := hb.pos
  refine ⟨min (min a b) (min c (1/(2*K))),by positivity,?_⟩
  intro r M η hr hx hy
  simp only [lt_min_iff] at hx hy
  have he := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp hy.2.2
  obtain ⟨θ,hi,hz,A,F,hA,hF⟩ := hb.tie hβ hr (by linarith only [he]) (h hr hx.1.1 hy.1.1)
  exact ⟨θ,hi,⟨A,F,hz,hA,hF⟩,h₁ hr hx.1.2 hy.1.2,h₂ hr hx.2.1 hy.2.1⟩

end HeatSelection.Cubic
