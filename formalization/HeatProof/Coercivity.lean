module

public import HeatProof.TimeModes

/-!
# Length-independent L² estimate for the Dirichlet system with vanishing endpoint data
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}

theorem pair_integrable (hx : MemLp x 2 (dt s T)) (hp : MemLp p 2 (dt s T)) :
    Integrable (fun t => pairSq (x t) (p t)) (dt s T) :=
  (norm_sq_integrable hx).add (norm_sq_integrable hp)

theorem mode_integral (hx : MemLp x 2 (dt s T)) (hp : MemLp p 2 (dt s T)) :
    Integrable (fun η => modeSq (modesOf s T (2*Real.pi*η) x p)) ∧
    (∫ η, modeSq (modesOf s T (2*Real.pi*η) x p)) = ∫ t, pairSq (x t) (p t) ∂dt s T := by
  obtain ⟨h₁,h₂⟩ := parseval hx
  obtain ⟨h₃,h₄⟩ := parseval hp
  refine ⟨h₁.add h₃,?_⟩
  change (∫ η, band s T x η + band s T p η) = _
  rw [integral_add h₁ h₃,h₂,h₄]
  exact (integral_add (norm_sq_integrable hx) (norm_sq_integrable hp)).symm

def LineEstimate (hg : Allowed g) (D : Linearized P a b) (σ C : ℝ) :=
  ∀ ⦃s T : ℝ⦄ ⦃x p v q h l : Path g⦄, Derivatives s T x v h → Derivatives s T p q l → s ≤ T →
    x s = 0 → x T = 0 → p s = 0 → p T = 0 →
    (∫ t, pairSq (x t) (p t) ∂dt s T) ≤ C * ∫ t,
      pairSq (forwardR hg D σ (x t) (p t) (v t) (h t))
        (backwardR D σ (x t) (p t) (q t) (l t)) ∂dt s T

theorem RegularLine.estimate (hr : RegularLine hg D σ) :
    ∃ C : ℝ, 0 < C ∧ LineEstimate hg D σ C := by
  obtain ⟨C,hC,hB⟩ := hr.square
  refine ⟨C,hC,?_⟩
  intro s T x p v q h l hx hp ht h₁ h₂ h₃ h₄
  obtain ⟨hf,hj⟩ := residual_mem hg D σ hx hp ht
  obtain ⟨hi,he⟩ := mode_integral (dt_memLp (hx.primitive.continuous ht) 2)
    (dt_memLp (hp.primitive.continuous ht) 2)
  obtain ⟨hi',he'⟩ := mode_integral hf hj
  rw [← he,← he',← integral_const_mul]
  exact integral_mono hi (hi'.const_mul C) (fun η =>
    hB (time_modes hg D σ (2*Real.pi*η) hx hp ht h₁ h₂ h₃ h₄))

theorem FrequencyLower.estimate (hp : Model P) {c : ℝ} (hl : FrequencyLower hp.geometry D c)
    (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ LineEstimate hp.geometry D 0 C :=
  (hl.regular hp hc).estimate

end HeatSelection
