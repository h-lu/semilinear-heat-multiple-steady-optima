module

public import HeatProof.CutSample

/-!
# Consequences of bounded and decaying normalized central differences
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


def Mild (U : ℕ → Sample m d a δ τ θ) :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ B : ℝ, ∀ᶠ n in atTop,
    ∀ t ∈ uIcc 0 (U n).s, |t| ≤ B → ‖(U n).Z t‖ ≤ M

theorem Mild.physical (h : Mild U) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ B : ℝ, ∀ᶠ n in atTop,
      ∀ t ∈ uIcc 0 (U n).s, |t| ≤ B → ‖(U n).J t‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := h
  have hc := zero_le_one.trans (d.coeff_large (U 0).h.planeLift.pos)
  have ha := (U 0).pair.large
  refine ⟨armFactor b d δ a τ θ+6*d.coeff δ*M,
    le_add_of_le_of_nonneg ha (by have := zero_le_one.trans hM;positivity),?_⟩
  intro B
  filter_upwards [hm B] with n hn t ht hb
  apply ((U n).upper ht).trans
  exact add_le_add (mul_le_of_le_one_right (zero_le_one.trans ha)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (U n).pair.rates.track.1.le) (abs_nonneg _))))
    (mul_le_mul_of_nonneg_left (hn t ht hb) (by positivity))

theorem transfer_past (hs : Tendsto (fun n => (U n).s) atTop atBot)
    (hf : ∀ R η : ℝ, 0 < η → ∃ s ≤ R, ∀ᶠ n in atTop, ‖(U n).Z s‖ ≤ η) :
    Fades (fun n => (U n).J) := by
  intro R η hη
  have hp := (U 0).pair.rates.track.1
  have hn := one_pos.trans_le (d.coeff_large (U 0).h.planeLift.pos)
  have hh : Tendsto (fun t : ℝ => armFactor b d δ a τ θ*Real.exp (-θ*|t|)) atBot (𝓝 0) := by
    have hi := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)).const_mul
      (armFactor b d δ a τ θ)
    rw [mul_zero] at hi
    refine hi.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    simp [abs_of_nonpos ht]
  obtain ⟨B,hB⟩ := eventually_atBot.1 (hh.eventually_le_const (half_pos hη))
  obtain ⟨s,hs',he⟩ := hf (min (min R B) 0) ((η/2)/(6*d.coeff δ)) (by positivity)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs'
  refine ⟨s,(le_min_iff.mp h₁).1,?_⟩
  filter_upwards [hs.eventually (eventually_le_atBot s),he] with n hk hv
  have hu : s ∈ uIcc 0 (U n).s := by
    rw [uIcc_of_ge (hk.trans h₂)];exact ⟨hk,h₂⟩
  exact ((U n).upper hu).trans ((add_le_add (hB s (le_min_iff.mp h₁).2)
    ((le_div_iff₀' (by positivity)).mp hv)).trans_eq (add_halves η))

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
