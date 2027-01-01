module

public import HeatProof.StayInterior

/-!
# Uniformity over all long horizons and all choices of minimizing trajectory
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
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


theorem uniform_runs (u : H g) {Q : ℝ → ℝ → (ℝ → E g) → Prop}
    (hm : ∀ ⦃A B T X⦄, A ≤ B → Q A T X → Q B T X)
    (hr : ∀ F Z, h.Runs F Z → (∀ n, (Z n 0).1 = u) →
      ∃ A, ∀ᶠ n in atTop, Q A (F n) (Z n)) :
    ∃ A, 0 < A ∧ ∀ᶠ T in atTop, ∀ X, h.Frame T X → (X 0).1 = u → Q A T X := by
  by_contra! he
  have hc (n : ℕ) : ∃ T : ℝ, (n:ℝ) ≤ T ∧ ∃ X, h.Frame T X ∧ (X 0).1 = u ∧
      ¬Q ((n:ℝ)+1) T X := frequently_atTop.mp (he _ (by positivity)) n
  choose F hf Z hz hu hn using hc
  have i : h.Runs F Z := ⟨tendsto_atTop_mono hf tendsto_natCast_atTop_atTop,hz⟩
  obtain ⟨A,hA⟩ := hr _ _ i hu
  obtain ⟨n,hk,hq⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)).and hA).exists
  exact hn n (hm (hk.trans (le_add_of_nonneg_right zero_le_one)) hq)

theorem uniform_stay (hs : -w.d < h.sigma u) (he : 0 < e) :
    ∃ A, 0 < A ∧ ∀ᶠ T in atTop, ∀ X, h.Frame T X → (X 0).1 = u → CloseOn w false X 0 T A e := by
  apply h.uniform_runs u (Q := fun A T X => CloseOn w false X 0 T A e)
  · exact fun _ _ _ _ hab hh => hh.mono hab
  intro F Z i hu
  obtain ⟨A,ha⟩ := (i.stay hu hs he).exists
  exact ⟨marginLength P w A,ha⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
