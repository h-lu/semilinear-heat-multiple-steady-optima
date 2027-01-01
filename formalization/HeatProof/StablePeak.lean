module

public import HeatProof.MotionCompact

/-!
# Quantitative exclusion of an early maximum on an almost repeating state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ α : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L ε δ : ℝ}

variable {X Y V Q H₀ L₀ : ℕ → Path g} {d : ℕ → ℝ} {τ U A : ℝ}

theorem expPair_tendsto {r : ℕ → ℝ} {X Y : ℕ → H g} {x p : H g}
    (α : ℝ) (hr : Tendsto r atTop (𝓝 t)) (hx : Tendsto X atTop (𝓝 x))
    (hp : Tendsto Y atTop (𝓝 p)) :
    Tendsto (fun n => expPair α (r n) (X n) (Y n)) atTop (𝓝 (expPair α t x p)) :=
  (((hr.const_mul α).rexp).pow 2).mul ((hx.norm.pow 2).add (hp.norm.pow 2))

theorem stable_no_peak (hp : Model P) (hg : Allowed g) (D : Linearized P a b)
    (ha : BoundedBy a R) (hα : 0 < α) (hτ : 0 < τ) (hA : τ ≤ A) (hu : τ+A < U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x p v q h l : Path g⦄ ⦃t : ℝ⦄,
      ApproxMotion hg D U δ x p v q h l →
      (∀ r ∈ Icc 0 U, expPair α r (x r) (p r) ≤ 1) →
      (∀ r ∈ Icc 0 τ, dist (x (τ+r)) (x r) ≤ δ) →
      t ∈ Icc 0 A → expPair α t (x t) (p t) ≠ 1 := by
  obtain ⟨T,ht,hT⟩ := exists_between hu
  have hAT : A ≤ T := by linarith
  have hτT := hA.trans hAT
  by_contra! hbad
  choose X Y V Q H₀ L₀ r hm hb he hr hmax using fun n =>
    hbad (Interpolation.mesh n) (Interpolation.mesh_pos n)
  have hd (n) : Interpolation.mesh n ≤ 1 := div_le_self zero_le_one (by simp)
  have he₀ (n) : dist (X n τ) (X n 0) ≤ Interpolation.mesh n := by
    simpa only [add_zero] using he n 0 (left_mem_Icc.mpr hτ.le)
  obtain ⟨x,p,σ,hσ,hlim,hx,hp'⟩ :=
    motion_compact hm hα.le hτ hτT hT hd Interpolation.mesh_tendsto hb he₀
  have h₁ : EqOn (offset τ x) x (Icc 0 τ) := by
    intro t ht'
    have hτt : τ+t ∈ Icc 0 T :=
      ⟨add_nonneg hτ.le ht'.1,(add_le_add_right (ht'.2.trans hA) τ).trans ht.le⟩
    have h := (hx.tendsto_at hτt).dist (hx.tendsto_at (Icc_subset_Icc_right hτT ht'))
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto h
      (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun n => he (σ n) _ ht'))
  have h₂ (s) (hs : s ∈ Icc 0 T) : expPair α s (x s) (p s) ≤ 1 :=
    le_of_tendsto (expPair_tendsto α tendsto_const_nhds (hx.tendsto_at hs)
      (hp'.tendsto_at hs)) (Eventually.of_forall fun n => hb (σ n) s (Icc_subset_Icc_right hT.le hs))
  obtain ⟨s,hs,i,hi,hl⟩ := isCompact_Icc.tendsto_subseq
    (x := r ∘ σ) (fun n => hr (σ n))
  have hl' : Tendsto ((r ∘ σ) ∘ i) atTop (𝓝[Icc 0 T] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun n =>
      Icc_subset_Icc_right hAT (hr (σ (i n)))⟩
  have hs' := Icc_subset_Icc_right hAT hs
  have h₃ := expPair_tendsto α hl
    ((uniform_subseq hx hi).tendsto_comp (hlim.state s hs') hl')
    ((uniform_subseq hp' hi).tendsto_comp (hlim.costate s hs') hl')
  exact hlim.no_peak hp ha hα hτ hA ht h₁ h₂ hs (tendsto_nhds_unique h₃
    (tendsto_const_nhds.congr (fun n => (hmax (σ (i n))).symm)))

end HeatSelection
