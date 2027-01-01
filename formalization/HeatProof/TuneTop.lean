module

public import HeatProof.ProfileLimit

/-!
# A uniform upper endpoint for tuning the target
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

theorem no_unbounded_top (hβ : 0 < β) (hs : Shrinking R ρ μ εₙ)
    (h : ∀ n, 1 ≤ Θ n) (ht : Tendsto Θ atTop atTop)
    (hz : ∀ n, Θ n ∈ zeroSet κ R (ρ n) β (μ n) (εₙ n)) : False := by
  have hR := (hs.valid 0).outer
  have hp n := κ.model (hs.valid n).geom hβ (Θ n) (μ n) (εₙ n)
  choose X hX using fun n => ((hp n).steady_exists (unitInput (ρ n) R)).exists
  choose U V hU using fun n => steady_profile (hp n) (hX n)
  obtain ⟨σ,hσ,u,v,hu,hv,hv'⟩ := profile_subseq hs hU
    (fun n => (amount_unit (hs.valid n).radius R).le)
    (tendsto_const_nhds.congr fun n => (mass_unit (hs.valid n).radius R).symm)
  have hl := κ.steady_limit ((hs.divide h).subseq hσ) (fun n => hU (σ n))
    (tendsto_const_nhds (x := (1:ℝ))) hv'
  have hi := square_vanish (hs.subseq hσ).radius hR hu (fun n => (hU (σ n)).value) β
  have hj := (hi.const_add (1/2)).div_atTop (ht.comp hσ.tendsto_atTop)
  have he := le_of_tendsto_of_tendsto' hl hj fun n =>
    zeroSet_unit hβ (hs.valid _) (h _) (hz _) (hX (σ n)) (hU (σ n))
  have hb := hv.arc.slope_of_flux hR.le (by linarith only [hv.flux])
  exact (show 0 < 1*v 0^3 by positivity).not_ge he

def Jointly (R : ℝ) (P : ℝ → ℝ → ℝ → Prop) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃r M η : ℝ⦄, Regime R r M η → r < δ → η < δ → P r M η

theorem joint_contra {L : ℕ → ℝ → ℝ → ℝ → Prop}
    (h : ¬∃ n, Jointly R (L n)) :
    ∃ ρ μ ε, Shrinking R ρ μ ε ∧ ∀ n, ¬L n (ρ n) (μ n) (ε n) := by
  simp only [Jointly] at h
  push Not at h
  choose ρ μ ε hh hr he hn using fun n => h n (1/((n:ℝ)+1)) (by positivity)
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨ρ,μ,ε,⟨hh,squeeze_zero (fun n => (hh n).radius.le) (fun n => (hr n).le) ht,
    squeeze_zero (fun n => (hh n).layer.le) (fun n => (he n).le) ht⟩,hn⟩

theorem tuning_top (κ : Kernels) (R : ℝ) (hβ : 0 < β) :
    ∃ T : ℝ, 1 ≤ T ∧ Jointly R (fun r M η => T ∉ zeroSet κ R r β M η) := by
  by_contra hn
  obtain ⟨ρ,μ,ε,hs,h⟩ := joint_contra (R := R)
    (L := fun n r M η => (n:ℝ)+1 ∉ zeroSet κ R r β M η)
    (by rintro ⟨n,h⟩;exact hn ⟨_,by simp,h⟩)
  exact no_unbounded_top hβ hs (Θ := fun n => (n:ℝ)+1)
    (fun n => by simp) (tendsto_atTop_mono (fun n => show (n:ℝ) ≤ n+1 by linarith)
      tendsto_natCast_atTop_atTop)
    (fun n => not_not.mp (h n))

end HeatSelection.Cubic
