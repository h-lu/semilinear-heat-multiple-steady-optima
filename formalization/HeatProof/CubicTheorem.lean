module

public import HeatProof.LoopGain

/-!
# Theorem 1.4 for the original interval problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
open Cubic

theorem theorem_1_4 (R β : ℝ) (hR : 0 < R) (hβ : 0 < β) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      let g : Geometry := ⟨1, r, R⟩
      ∃ z : Space g → ℝ, Test (annulus g) z ∧ (∀ ξ, z (-ξ) = z ξ) ∧
        let P := cubic g β z
        Model P ∧
        (∃ (a b : H g) (v w : U g), a ≠ b ∧ wells P = {a, b} ∧
          optima P = {(a, v), (b, w)} ∧ StrictFrequency P a ∧ StrictFrequency P b) ∧
        rho P < m P ∧ ∃ L u y, Loop P L u y ∧ cost P L u y / L < m P := by
  obtain ⟨κ⟩ := kernels_exist
  obtain ⟨T,hT,δ,hδ,h⟩ := cubic_wells κ hR hβ
  refine ⟨min (R/2) δ,by positivity,(min_le_left _ _).trans (half_lt_self hR).le,?_⟩
  intro r hr hr'
  obtain ⟨hs,hδ'⟩ := lt_min_iff.mp hr'
  have hg := allowed hr (hs.trans (half_lt_self hR))
  obtain ⟨ε,U,Y,y,u,he⟩ := periodic_example hg
  obtain ⟨M,hM,hm⟩ := he.gain κ hβ hT
  let η := min (min (width R/2) (1/M)) (δ/2)
  have hη : 0 < η := by have := width_pos hR;unfold η;positivity
  have h₁ : η ≤ width R/2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : η ≤ 1/M := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hp : Regime R r M η := by
    refine ⟨hr,hs.le,hη,by linarith only [h₁],?_⟩
    rw [abs_of_pos hM,mul_comm]
    exact (le_div_iff₀ hM).mp h₂
  obtain ⟨θ,hi,ht⟩ := h hp hδ' h₃
  have hmodel := κ.model hg hβ θ M η
  have hloop := he.loop (κ.problem R r β θ M η) rfl
  have hc := (hm hp hi).trans_eq (ht.base hmodel)
  obtain ⟨A,F,hA,hw,ho,hf,hf'⟩ := ht
  exact ⟨κ.data R r β θ M η,κ.test hr hη hp.inside β θ M,κ.even R r β θ M η,hmodel,
    ⟨0,A,0,F,hA,hw,ho,hf,hf'⟩,(hloop.lower hmodel).trans_lt hc,cycle ε,u,y,hloop,hc⟩

end HeatSelection
