module

public import HeatProof.TangentLimit

/-!
# Passing the true adjoint stationarity and equal-cost identities to the limit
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

theorem stationary_limit (hβ : 0 < β) (hs : Shrinking R ρ μ εₙ)
    (ho : ∀ n, Tied κ β (Θ n) (μ n) (εₙ n) (X₁ n) (G₁ n))
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (ht : Tendsto Θ atTop (𝓝 θ))
    (hu : FieldLimit (-R) R U₁ u) (hv : TraceLimit R V₁ (v 0))
    (hd : PointData R b u (fun t => u t^3) v) (h₀ : 0 < v 0)
    (hb : ∀ n, amount (G₂ n) ≤ C)
    (hm : Tendsto (fun n => mass (G₂ n)) atTop (𝓝 a))
    (hj : Tendsto (fun n => 2*ρ n*⟪G₁ n,G₂ n⟫_ℝ) atTop (𝓝 c)) :
    2*jacSlope (plus R u) v R*c = a*(3*θ*v 0^2) := by
  have hR := (hs.valid 0).outer
  choose Y X W he hX h using fun n => (ho n).tangent hβ (hs.valid n) (hp n) (G₂ n)
  obtain ⟨σ,hσ,x,p,hx,hp',hw⟩ := tangent_subseq hs he hu hd.symm hb hm
  have hl := tangent_read κ (hs.subseq hσ) (fun n => hp (σ n)) (fun n => he (σ n))
    (hu.subseq hσ) hx (hv.subseq hσ) hw (ht.comp hσ.tendsto_atTop)
  have hi := obs_vanish (hs.subseq hσ).radius hR (hu.subseq hσ) hx
    (fun n => (hp (σ n)).value) (fun n => hX (σ n)) (2*β)
  have heq : c+0 = θ*(3*v 0^2*p 0) := by
    refine tendsto_nhds_unique (((hj.comp hσ.tendsto_atTop).add hi).congr
      (fun n => ?_)) hl
    simp only [Function.comp_apply]
    rw [← h (σ n)]
    ring
  have hz := hd.arc.jac_relation hR h₀ hp'.eqn hp'.wall
  rw [← hp'.flux,hz,show c=θ*(3*v 0^2*p 0) by linarith only [heq]]
  ring

theorem tie_limit (hβ : 0 < β) (hs : Shrinking R ρ μ εₙ)
    (ho : ∀ n, Tied κ β (Θ n) (μ n) (εₙ n) (X₁ n) (G₁ n))
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (ht : Tendsto Θ atTop (𝓝 θ))
    (hu : FieldLimit (-R) R U₁ u) (hv : TraceLimit R V₁ b)
    (hc : Tendsto (fun n => amount (G₁ n)) atTop (𝓝 c)) :
    c^2/2 = θ*b^3 := by
  have hl := κ.steady_limit hs hp ht hv
  have hi := square_vanish hs.radius (hs.valid 0).outer hu (fun n => (hp n).value) β
  have hj := ((hc.pow 2).div_const 2).add hi
  rw [add_zero] at hj
  exact tendsto_nhds_unique hj (hl.congr fun n =>
    ((ho n).reward hβ (hs.valid n) (hp n)).symm)

end HeatSelection.Cubic
