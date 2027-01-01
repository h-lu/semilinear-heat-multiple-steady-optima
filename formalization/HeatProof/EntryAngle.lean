module

public import HeatProof.CoalescingPhase

/-!
# A uniform angle estimate for the initial condition near the coalescing equilibria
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


theorem angle (m : Margin b) (d : Decay D) (a τ : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ht : δ < θ) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ u : Sample m d a δ τ θ, u.w.ε < c → A ≤ u.s →
      u.Starts K L → ‖u.x‖ ≤ c → ‖u.y‖ ≤ c →
      c ≤ ‖(u.start L 0).1‖ + |(u.Z 0).2| := by
  by_contra! hn
  choose U he hs hu hx hy hf using fun n : ℕ =>
    hn (n+1) (1/((n:ℝ)+1)) (by positivity) (by positivity)
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hw : Small (fun n => (U n).w) :=
    squeeze_zero (fun n => (U n).w.ep.le) (fun n => (he n).le) h₀
  have h₁ : Tendsto (fun n => (U n).s) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hs n))
      tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n => (U n).x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hx h₀)
  have h₃ : Tendsto (fun n => (U n).y) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hy h₀)
  have h₄ : Tendsto (fun n => ((U n).Z 0).2) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (hf n).le) h₀)
  exact initial_impossible h₁ hw hu (mild_zero hw h₂ h₃ h₄) hK hL ht
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (le_add_of_nonneg_right (abs_nonneg _)).trans (hf n).le) h₀))

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
