module

public import HeatProof.TurningPair

/-!
# Uniqueness of the initial adjoint for each sufficiently long horizon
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


theorem paired (u : H g) (ha : h.h.Shear P.tolerance) :
    ∀ᶠ T in atTop, ∀ X Y, h.Frame T X → h.Frame T Y →
      (X 0).1 = u → (Y 0).1 = u →
      |h.value T Y| ≤ |h.value T X| → X 0 = Y 0 := by
  by_contra hh
  rw [not_eventually] at hh
  push Not at hh
  choose F hf Z W hx hy hu hv ho hn using fun n : ℕ => frequently_atTop.mp hh n
  have ht := tendsto_atTop_mono hf tendsto_natCast_atTop_atTop
  have i : h.Runs F Z := ⟨ht,hx⟩
  have j : h.Runs F W := ⟨ht,hy⟩
  rcases le_or_gt (h.sigma u) 0 with hs|hs
  · exact i.crossing_pair j hu hv hs ha hn ho
  exact i.turning_pair j hu hv hs hn ho

theorem same_price (u : H g) (ha : h.h.Shear P.tolerance) :
    ∀ᶠ T in atTop, ∀ X Y, w.Best K T X → w.Best K T Y →
      (X 0).1 = u → (Y 0).1 = u → X 0 = Y 0 := by
  filter_upwards [h.frames,h.paired u ha] with T hf hh X Y hi hj hx hy
  rcases le_total |h.value T Y| |h.value T X| with he|he
  · exact hh _ _ (hf _ hi) (hf _ hj) hx hy he
  exact (hh _ _ (hf _ hj) (hf _ hi) hy hx he).symm

end Prepared

end Settings

end Datum
end HeatSelection.Switch
