module

public import HeatProof.TuningBounds

/-!
# The closed set of tracking parameters for which zero is globally optimal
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

def zeroSet (κ : Kernels) (R r β M η : ℝ) :=
  {θ : ℝ | (0,0) ∈ optima (κ.problem R r β θ M η)}

theorem scaled_nonneg (hr : 0 < r) (P : Problem (segment r R)) (A : H (segment r R))
    (F : U (segment r R)) : 0 ≤ scaled P A F ↔ running P 0 0 ≤ running P A F := by
  rw [scaled,mul_nonneg_iff_of_pos_left (by positivity),sub_nonneg]

theorem zeroSet_iff (hβ : 0 < β) (hr : Regime R r M η) :
    θ ∈ zeroSet κ R r β M η ↔ ∀ A F, Steady (κ.problem R r β 0 M η) A F →
      0 ≤ scaled (κ.problem R r β θ M η) A F := by
  constructor
  · exact fun h A F hA => (scaled_nonneg hr.radius _ _ _).mpr (h.2 A F hA)
  intro h
  exact ⟨Steady.zero (κ.model hr.geom hβ θ M η),fun A F ha =>
    (scaled_nonneg hr.radius _ _ _).mp (h A F ha)⟩

theorem zeroSet_closed (κ : Kernels) (hβ : 0 < β) (hr : Regime R r M η) :
    IsClosed (zeroSet κ R r β M η) := by
  have he : zeroSet κ R r β M η = {θ | ∀ A F, Steady (κ.problem R r β 0 M η) A F →
      0 ≤ scaled (κ.problem R r β θ M η) A F} := Set.ext fun _ => zeroSet_iff hβ hr
  rw [he,ofPred_forall]
  apply isClosed_iInter
  intro A
  rw [ofPred_forall]
  apply isClosed_iInter
  intro F
  by_cases ha : Steady (κ.problem R r β 0 M η) A F
  · simp only [ha,true_implies]
    apply isClosed_le continuous_const
    obtain ⟨u,v,h⟩ := steady_profile (κ.model hr.geom hβ 0 M η) ha
    have hf (θ : ℝ) := Kernels.scaled_eq (κ.model hr.geom hβ θ M η) hr.layer hr.inside
      h.continuous h.value F
    simp_rw [hf,Kernels.reward]
    fun_prop
  simp [ha]

theorem TuningBounds.start (hb : TuningBounds κ R T K) (hβ : 0 < β)
    (hr : Regime R r M η) (hη : 2*K*η < 1) : 0 ∈ zeroSet κ R r β M η := by
  apply (zeroSet_iff hβ hr).mpr
  intro A F ha
  by_cases h : F = 0
  · subst F
    have hp := κ.model hr.geom hβ 0 M η
    rw [ha.state_unique (Steady.zero hp) hp,scaled,sub_self,mul_zero]
  by_contra! hn
  have hh := (hb.separation hβ hr (left_mem_Icc.mpr (zero_le_one.trans hb.top)) ha hn.le h).1
  exact hη.not_ge (by simpa using hh)

end HeatSelection.Cubic
