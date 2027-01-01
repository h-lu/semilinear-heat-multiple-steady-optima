module

public import HeatProof.RegularCut

/-!
# Uniform initial transversality with respect to the conserved energy away from zero speed
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}

namespace Sample
variable (u : Sample m d a δ τ θ)

variable {U : ℕ → Sample m d a δ τ θ} {σ : ℕ → ℕ}

variable {η c : ℝ}


theorem mild_regular (hc : 0 < c) (hk : ∀ n, (U n).RegularCut c)
    (he : Tendsto (fun n => (U n).mismatch) atTop (𝓝 0)) : Mild U := by
  have hp := (U 0).h.planeLift.pos
  have hh := stretch_pos b d hp (U 0).h.fit.positive (U 0).pair.first.pos hc
  refine ⟨stretch b d δ a τ c+1,le_add_of_nonneg_left hh.le,?_⟩
  intro M
  have hi := he.const_mul (growth d δ M/(D.inertia/4*c))
  rw [mul_zero] at hi
  filter_upwards [hi.eventually_le_const one_pos] with n hn t ht ht'
  refine ((hk n).control hc ht').trans (add_le_add (mul_le_of_le_one_right hh.le ?_) hn)
  have h₁ := (U n).pair.first.central.inside t ht
  have h₂ := (U n).pair.second.central.inside t ht
  linarith only [h₁,h₂,(U n).h.extent_lt]

theorem entry_energy (m : Margin b) (d : Decay D) (a τ : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ht : δ < θ) (hc : 0 < c) :
    ∃ A e : ℝ, 0 < A ∧ 0 < e ∧ ∀ u : Sample m d a δ τ θ, u.w.ε < e → A ≤ u.s →
      u.Starts K L → u.RegularCut c → e ≤ ‖(u.start L 0).1‖+u.mismatch := by
  by_contra! hn
  choose U he hs hu hk hf using fun n : ℕ =>
    hn (n+1) (1/((n:ℝ)+1)) (by positivity) (by positivity)
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hw : Small (fun n => (U n).w) :=
    squeeze_zero (fun n => (U n).w.ep.le) (fun n => (he n).le) h₀
  have h₁ : Tendsto (fun n => (U n).s) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hs n))
      tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n => (U n).mismatch) atTop (𝓝 0) :=
    squeeze_zero (fun n => (U n).mismatch_nn)
      (fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (hf n).le) h₀
  exact initial_impossible h₁ hw hu (mild_regular hc hk h₂) hK hL ht
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (le_add_of_nonneg_right (U n).mismatch_nn).trans (hf n).le) h₀))

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
