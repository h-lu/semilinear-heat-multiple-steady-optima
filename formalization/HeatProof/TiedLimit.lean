module

public import HeatProof.StationaryLimit

/-!
# Characterization of every subsequential limit of nonzero global ties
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

theorem limit_of_tied (hβ : 0 < β) (hs : Shrinking R ρ μ εₙ)
    (ho : ∀ n, Tied κ β (Θ n) (μ n) (εₙ n) (X₁ n) (G₁ n))
    (hp : ∀ n, Profile (X₁ n) (G₁ n) (U₁ n) (V₁ n))
    (ht : Tendsto Θ atTop (𝓝 θ)) (hθ : 0 ≤ θ)
    (hu : FieldLimit (-R) R U₁ u) (hv : TraceLimit R V₁ (v 0))
    (hd : PointData R a u (fun t => u t^3) v)
    (hb : ∀ n, amount (G₁ n) ≤ C)
    (hm : Tendsto (fun n => mass (G₁ n)) atTop (𝓝 a))
    (hc : Tendsto (fun n => amount (G₁ n)) atTop (𝓝 c)) (h₀ : 0 < c) :
    Matched R θ (plus R u) v := by
  have hR := (hs.valid 0).outer
  have hr n := (hs.valid n).radius
  have he := tie_limit hβ hs ho hp ht hu hv hc
  have hi : 0 < θ*v 0^3 := he ▸ (by positivity : 0 < c^2/2)
  have hn : 0 < v 0 := by
    by_contra! hn
    apply hi.not_ge
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos hθ (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)
  have h₁ := stationary_limit hβ hs ho hp ht hu hv hd hn hb hm
    ((hc.pow 2).congr fun n => by rw [real_inner_self_eq_norm_sq,amount_sq (hr n)])
  have h₂ := stationary_limit hβ hs ho hp ht hu hv hd hn
    (G₂ := fun n => unitInput (ρ n) R) (fun n => (amount_unit (hr n) R).le)
    (tendsto_const_nhds.congr fun n => (mass_unit (hr n) R).symm)
    (hm.congr fun n => (pair_unit (hr n) _).symm)
  rw [one_mul] at h₂
  apply hd.arc.matched hR hθ (sq_pos_of_pos h₀) he
  · rw [hd.flux]
    exact h₁
  rw [hd.flux]
  exact h₂

structure Shape (R θ : ℝ) (u v : ℝ → ℝ) : Prop where
  symm : Reflected R u
  matched : Matched R θ (plus R u) v

theorem Shape.unique (ha : Shape R θ u v) (hb : Shape R θ₀ w p) (hR : 0 < R) :
    v 0 = p 0 ∧ EqOn u w (Icc (-R) R) := by
  have h := ha.matched.unique hb.matched hR
  exact ⟨h.1,ha.symm.determine hb.symm h.2⟩

end HeatSelection.Cubic
