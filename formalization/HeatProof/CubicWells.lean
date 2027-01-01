module

public import HeatProof.JointExclusion

/-!
# Two and only two steady optima with strict frequency tests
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

def TwoWells (P : Problem (segment r R)) :=
  ∃ (A : H (segment r R)) (F : U (segment r R)), (0 : H (segment r R)) ≠ A ∧
    wells P = {0,A} ∧ optima P = {(0,0),(A,F)} ∧ StrictFrequency P 0 ∧ StrictFrequency P A

theorem TwoWells.base (hp : Model P) (h : TwoWells P) : running P 0 0 = HeatSelection.m P := by
  obtain ⟨A,F,_,_,ho,_⟩ := h
  exact ((mem_optima_iff hp).mp (show ((0,0) : H (segment r R) × U (segment r R)) ∈ optima P by
    rw [ho];simp)).2

theorem Tied.only (hβ : 0 < β) (hr : Regime R r M η)
    (hi : θ ∈ Icc 0 T) (h : Tied κ β θ M η A F)
    (hn : ¬Bad κ R r β T M η false) :
    optima (κ.problem R r β θ M η) = {(0,0),(A,F)} := by
  have hp := κ.model hr.geom hβ θ M η
  ext ⟨Y,I⟩
  rw [mem_insert_iff,mem_singleton_iff]
  constructor
  · intro ho
    by_cases hz : I = 0
    · subst I
      exact Or.inl (Prod.ext (ho.1.state_unique (Steady.zero hp) hp) rfl)
    by_cases he : I = F
    · subst I
      exact Or.inr (Prod.ext (ho.1.state_unique h.optimal.1 hp) rfl)
    have h' : Tied κ β θ M η Y I := ⟨h.zero,ho,hz⟩
    obtain ⟨u,v,hu⟩ := steady_profile hp h.optimal.1
    obtain ⟨w,l,hw⟩ := steady_profile hp ho.1
    obtain ⟨L,hL⟩ := secant_trial hβ hr h hu h' hw he
    exact (hn ⟨θ,hi,A,Y,F,I,u,v,w,l,h,h',hu,hw,L,hL⟩).elim
  rintro (he|he)
  · rw [he];exact h.zero
  rw [he];exact h.optimal

theorem Tied.two (hβ : 0 < β) (hr : Regime R r M η)
    (hi : θ ∈ Icc 0 T) (h : Tied κ β θ M η A F)
    (hf : ¬Bad κ R r β T M η true) (hn : ¬Bad κ R r β T M η false) :
    TwoWells (κ.problem R r β θ M η) := by
  have hp := κ.model hr.geom hβ θ M η
  have ho := h.only hβ hr hi hn
  refine ⟨A,F,?_,?_,ho,strict_zero hp ⟨(0,0),h.zero,rfl⟩,?_⟩
  · intro he
    subst A
    exact h.nonzero (h.optimal.1.input_unique (Steady.zero hp) hp.geometry)
  · rw [wells,ho,image_insert_eq,image_singleton]
  by_contra H
  obtain ⟨u,v,hu⟩ := steady_profile hp h.optimal.1
  obtain ⟨L⟩ := harmonic_trial hβ hr h hu H
  exact hf ⟨θ,hi,A,A,F,F,u,v,u,v,h,h,hu,hu,L,show u = u ∧ v = v from ⟨rfl,rfl⟩⟩

theorem cubic_wells (κ : Kernels) (hR : 0 < R) (hβ : 0 < β) :
    ∃ T : ℝ, 1 ≤ T ∧ Jointly R (fun r M η =>
      ∃ θ ∈ Icc 0 T, TwoWells (κ.problem R r β θ M η)) := by
  obtain ⟨T,hT,ht⟩ := tuning_top κ R hβ
  obtain ⟨K,hK⟩ := tuning_bounds κ hR hT
  obtain ⟨δ,hδ,h⟩ := hK.joint hβ ht
  refine ⟨T,hT,δ,hδ,?_⟩
  intro r M η hr hx hy
  obtain ⟨θ,hi,⟨A,F,ha⟩,hf,hn⟩ := h hr hx hy
  exact ⟨θ,hi,ha.two hβ hr hi hf hn⟩

end HeatSelection.Cubic
