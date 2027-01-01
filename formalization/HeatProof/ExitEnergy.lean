module

public import HeatProof.RemotePhase

/-!
# Transversality of a regular exit for the conserved energy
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


theorem fade_regular (hs : Tendsto (fun n => (U n).s) atTop atBot)
    (hw : Small (fun n => (U n).w)) (hc : 0 < c) (hk : ∀ n, (U n).RegularCut c)
    (hx : Tendsto (fun n => (U n).h.energy (U n).x) atTop (𝓝 0))
    (hy : Tendsto (fun n => (U n).h.energy (U n).y) atTop (𝓝 0))
    (he : Tendsto (fun n => (U n).mismatch) atTop (𝓝 0)) :
    ∀ L η : ℝ, 0 < η → ∃ t ≤ L, ∀ᶠ n in atTop, ‖(U n).Z t‖ ≤ η := by
  intro L η hη
  have hp := stretch_pos b d (U 0).h.planeLift.pos (U 0).h.fit.positive (U 0).pair.first.pos hc
  let R := η/(4*stretch b d δ a τ c)
  have hr : 0 < R := by unfold R;positivity
  obtain ⟨t,ht,hh⟩ := far_pair hs hw hk hx hy L hr
  have hi := he.const_mul (growth d δ |t|/(D.inertia/4*c))
  rw [mul_zero] at hi
  refine ⟨t,ht,?_⟩
  filter_upwards [hh,hi.eventually_le_const (half_pos hη)] with n hn hh'
  have h₁ : R*(4*stretch b d δ a τ c) = η := div_mul_cancel₀ _ (by positivity)
  linarith only [(hk n).control hc (le_refl |t|),h₁,hh',
    mul_le_mul_of_nonneg_left (add_le_add hn.1 hn.2) hp.le]

theorem exit_energy (m : Margin b) (d : Decay D) (a τ : ℝ) (p : Mode g)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (ht : δ < θ) (hc : 0 < c) :
    ∃ A e : ℝ, 0 < A ∧ 0 < e ∧ ∀ u : Sample m d a δ τ θ, u.w.ε < e → u.s ≤ -A →
      u.Ends K L p → u.RegularCut c → |u.h.energy u.x| ≤ e → |u.h.energy u.y| ≤ e →
        e ≤ u.mismatch := by
  by_contra! hn
  choose U he hs hu hk hx hy hf using fun n : ℕ =>
    hn (n+1) (1/((n:ℝ)+1)) (by positivity) (by positivity)
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hw : Small (fun n => (U n).w) :=
    squeeze_zero (fun n => (U n).w.ep.le) (fun n => (he n).le) h₀
  have h₁ : Tendsto (fun n => (U n).s) atTop atBot := by
    refine tendsto_atBot.2 fun r => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (-r))] with n hn
    linarith only [hn,hs n]
  have h₂ : Tendsto (fun n => (U n).mismatch) atTop (𝓝 0) :=
    squeeze_zero (fun n => (U n).mismatch_nn) (fun n => (hf n).le) h₀
  have h₃ : Tendsto (fun n => (U n).h.energy (U n).x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hx h₀)
  have h₄ : Tendsto (fun n => (U n).h.energy (U n).y) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hy h₀)
  exact final_impossible h₁ hw hu (mild_regular hc hk h₂) hK hL ht
    (fade_regular h₁ hw hc hk h₃ h₄ h₂)

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
