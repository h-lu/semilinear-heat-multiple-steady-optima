module

public import HeatProof.IncrementFormula

/-!
# Bounds and one-sided comparisons using the exact feedback coefficient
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
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


open Bounds

def sourceFactor (D : Datum g) (C : ℝ) := ceilingN D + C + 2

theorem sourceFactor_pos (D : Datum g) (hc : 0 ≤ C) : 1 ≤ sourceFactor D C := by
  unfold sourceFactor
  linarith only [ceilingN_pos D,hc]

theorem source_bound (hw : w.Slim) (hc : 0 ≤ C) (hy : BoundedBy (Y t).2 C)
    (hM : 0 ≤ M) (hm : PairBound (deltaPath z X Y t) M) :
    BoundedBy (w.loadDiff z X Y t) (sourceFactor D C*M) := by
  filter_upwards [load_increment hw hc hy hm,hm.1,D.weight_bound.choose_spec.2] with ξ hf hx hn
  obtain ⟨r,_,hr⟩ := hf
  have hk := w.gain_range ξ r
  have hu : w.gain ξ r ≤ ceilingN D :=
    hk.2.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) D.threshold_pos.le)
  have hh := mul_le_mul hu hx (abs_nonneg _) (ceilingN_pos D).le
  rw [← abs_of_nonneg hk.1,← abs_mul] at hh
  have hi := abs_sub_abs_le_abs_sub (w.loadDiff z X Y t ξ)
    (w.gain ξ r*(deltaPath z X Y t).1 ξ)
  unfold sourceFactor
  unfold defectSize at hr
  linarith only [hh,hr,hi,mul_le_of_le_one_left (show 0 ≤ (C+2)*M by positivity)
    w.range.small]

theorem source_order (hw : w.Slim) (hc : 0 ≤ C) (hy : BoundedBy (Y t).2 C)
    (hm : PairBound (deltaPath z X Y t) M) (he : defectSize w.ε C M ≤ e)
    {x y : H g} (hu : ∀ᵐ ξ ∂dx g, ∀ r ∈ uIcc ((X t).1 ξ) ((Y t).1 ξ),
      y ξ ≤ w.gain ξ r*x ξ) :
    D.lower_source ((deltaPath z X Y t).1-x) (w.loadDiff z X Y t-y+e • ones g) := by
  filter_upwards [load_increment hw hc hy hm,hu,Lp.coeFn_sub (deltaPath z X Y t).1 x,
    Lp.coeFn_sub (w.loadDiff z X Y t) y,Lp.coeFn_add (w.loadDiff z X Y t-y) (e • ones g),
    Lp.coeFn_smul e (ones g),ones_ae (g := g)] with ξ hf hu h₁ h₂ h₃ h₄ h₅
  obtain ⟨r,hr,hj⟩ := hf
  have hk := w.gain_range ξ r
  rw [h₁,Pi.sub_apply,h₃,Pi.add_apply,h₂,Pi.sub_apply,h₄,Pi.smul_apply,smul_eq_mul,h₅,mul_one]
  have hh : ∀ a : ℝ, D.threshold*D.N ξ*min a 0 ≤ w.gain ξ r*a := fun a =>
    (mul_le_mul_of_nonpos_right hk.2 (min_le_right a _)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hk.1)
  apply (hh _).trans
  linarith only [(abs_le.mp (hj.trans he)).1,hu _ hr]

end Datum.Well
end HeatSelection.Switch
