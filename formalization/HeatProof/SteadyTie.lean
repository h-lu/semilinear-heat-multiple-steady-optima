module

public import HeatProof.TuneTop

/-!
# Identities of a nonzero globally minimizing control tied with zero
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

structure Tied (κ : Kernels) (β θ M η : ℝ) (A : H (segment r R)) (F : U (segment r R)) :
    Prop where
  zero : θ ∈ zeroSet κ R r β M η
  optimal : (A,F) ∈ optima (κ.problem R r β θ M η)
  nonzero : F ≠ 0

theorem Tied.triple (h : Tied κ β θ M η A F) (hp : Model (κ.problem R r β θ M η)) :
    ∃ B, Triple (κ.problem R r β θ M η) A F B := by
  obtain ⟨G,B,ht⟩ := hp.triple (show A ∈ wells (κ.problem R r β θ M η)
    from ⟨(A,F),h.optimal,rfl⟩)
  have he : G = F := ht.1.1.input_unique h.optimal.1 hp.geometry
  exact ⟨B,he ▸ ht⟩

theorem Tied.eq (h : Tied κ β θ M η A F) (hp : Model (κ.problem R r β θ M η)) :
    scaled (κ.problem R r β θ M η) A F = 0 := by
  rw [scaled,((mem_optima_iff hp).mp h.optimal).2,((mem_optima_iff hp).mp h.zero).2,
    sub_self,mul_zero]

theorem Tied.bounds (h : Tied κ β θ M η A F) (hβ : 0 < β)
    (hb : TuningBounds κ R T K) (hr : Regime R r M η) (hi : θ ∈ Icc 0 T) :
    1 ≤ 2*K*(T+1)*amount F ∧ amount F ≤ √(2*K*(T+1)) :=
  (hb.separation hβ hr hi h.optimal.1 (h.eq (κ.model hr.geom hβ θ M η)).le h.nonzero).2

theorem Tied.reward (h : Tied κ β θ M η A F) (hβ : 0 < β)
    (hr : Regime R r M η) (ha : Profile A F u v) :
    amount F^2/2+r*β*‖observe (segment r R) A‖^2 = κ.reward R η θ M u := by
  have hp := κ.model hr.geom hβ θ M η
  have he := h.eq hp
  rw [Kernels.scaled_eq hp hr.layer hr.inside ha.continuous ha.value,sub_eq_zero] at he
  exact he

theorem Tied.tangent (h : Tied κ β θ M η A F) (hβ : 0 < β)
    (hr : Regime R r M η) (ha : Profile A F u v) (G : U (segment r R)) :
    ∃ X x p, Line G x p (fun t => 3*u t^2*x t) ∧ read (X : H (segment r R)) =ᵐ[dt (-R) R] x ∧
      2*r*⟪F,G⟫_ℝ+2*r*β*⟪observe (segment r R) A,observe (segment r R) X⟫_ℝ =
        κ.reward R η θ M x := by
  have hp := κ.model hr.geom hβ θ M η
  obtain ⟨B,ht⟩ := h.triple hp
  obtain ⟨D⟩ := ht.linearized hp
  obtain ⟨L,hl⟩ := D.inverse_exists hp (ht.1.1.bound hp le_rfl)
  let X := L (inject hr.geom G)
  have he : Dirichlet X (D.Q X-inject hr.geom G) := hl _
  obtain ⟨x,p,hx,hv⟩ := read_dirichlet hr.geom he
  have hc := hx.cont (neg_le_self hr.outer.le)
  refine ⟨X,x,p,⟨⟨hx.congr ?_,hx.left,hx.right⟩,hr.geom,
    continuousOn_const.mul (ha.continuous.pow 2) |>.mul hc⟩,hv,
    Kernels.minimal hp ht hr.layer hr.inside hc hv he⟩
  filter_upwards [read_sub (D.Q X) (inject hr.geom G),read_Q D X,read_inject hr.geom G,
    hv,ha.value] with t h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅]

end HeatSelection.Cubic
