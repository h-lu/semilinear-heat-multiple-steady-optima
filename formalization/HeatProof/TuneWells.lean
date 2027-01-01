module

public import HeatProof.TuningEdge

/-!
# A genuine tie of global steady minima for the fixed target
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

theorem TuningBounds.approach (hb : TuningBounds κ R T K) (hβ : 0 < β)
    (hr : Regime R r M η)
    (hθ : θ ≤ θ₀) (hi : θ₀ ∈ Icc 0 T) (hn : θ₀ ∉ zeroSet κ R r β M η) :
    ∃ A F, Steady (κ.problem R r β θ M η) A F ∧ 1 ≤ 2*K*(T+1)*amount F ∧
      scaled (κ.problem R r β θ M η) A F ≤ (θ₀-θ)*(2*K*(T+1)) := by
  rw [zeroSet_iff hβ hr] at hn
  push Not at hn
  obtain ⟨A,F,ha,hc⟩ := hn
  have hp := κ.model hr.geom hβ θ₀ M η
  change Steady (κ.problem R r β θ₀ M η) A F at ha
  have he : F ≠ 0 := by
    intro he
    subst F
    rw [ha.state_unique (Steady.zero hp) hp,scaled,sub_self,mul_zero] at hc
    exact lt_irrefl _ hc
  refine ⟨A,F,ha,(hb.separation hβ hr hi ha hc.le he).2.1,?_⟩
  obtain ⟨u,v,hu⟩ := steady_profile hp ha
  rw [Kernels.scaled_eq hp hr.layer hr.inside hu.continuous hu.value,Kernels.reward] at hc
  rw [Kernels.scaled_eq (κ.model hr.geom hβ θ M η) hr.layer hr.inside hu.continuous hu.value,
    Kernels.reward]
  linarith only [hc,mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hb.low hr hu)) (sub_nonneg.mpr hθ)]

theorem TuningBounds.tie (hb : TuningBounds κ R T K) (hβ : 0 < β)
    (hr : Regime R r M η) (hη : 2*K*η < 1) (ht : T ∉ zeroSet κ R r β M η) :
    ∃ θ, θ ∈ Icc 0 T ∧ θ ∈ zeroSet κ R r β M η ∧
      ∃ A F, (A,F) ∈ optima (κ.problem R r β θ M η) ∧ F ≠ 0 := by
  obtain ⟨θ,hθ,hz,Θ,hl,h⟩ := hb.edge hβ hr hη ht
  choose X G hs h₁ h₂ using fun n =>
    hb.approach hβ hr (h n).1 (h n).2.1 (h n).2.2
  have hp := κ.model hr.geom hβ θ M η
  let P := κ.problem R r β θ M η
  have he : Tendsto (fun n => scaled P (X n) (G n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (zeroSet_iff hβ hr).mp hz _ _ (hs n)) h₂
    simpa only [sub_self,zero_mul] using (hl.sub_const θ).mul_const (2*K*(T+1))
  have hm : running P 0 0 = m P := ((mem_optima_iff hp).mp hz).2
  have hj : Tendsto (fun n => running P (X n) (G n)) atTop (𝓝 (m P)) := by
    have hj := (he.div_const (2*r)).add_const (running P 0 0)
    rw [zero_div,zero_add,hm] at hj
    refine hj.congr fun n => ?_
    have := hr.radius
    rw [scaled,mul_div_cancel_left₀ _ (by positivity),← hm,sub_add_cancel]
  obtain ⟨A,F,σ,hσ,_,hg,ha⟩ := hp.minimizing_steady_subseq hs hj
  refine ⟨θ,hθ,hz,A,F,ha,?_⟩
  have hw := ge_of_tendsto ((hg.norm.const_mul (√(2*r))).const_mul (2*K*(T+1)))
    (Eventually.of_forall fun n => h₁ (σ n))
  intro hn
  rw [hn,norm_zero,mul_zero,mul_zero] at hw
  exact zero_lt_one.not_ge hw

end HeatSelection.Cubic
