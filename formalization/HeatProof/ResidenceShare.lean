module

public import HeatProof.SplitTiming

/-!
# Elimination of the common energy and the exact residence fraction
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


theorem shares (u : H g) :
    0 < share w.tuning (h.index u) ∧ share w.tuning (h.index u) < 1 := by
  have hz := (h.h.roots false).1.pos
  have ha := mul_pos (h.index_pos u) (h.h.roots true).1.pos
  change 0 < w.rate false/(w.rate false+(h.index u:ℝ)*w.rate true) ∧
    w.rate false/(w.rate false+(h.index u:ℝ)*w.rate true) < 1
  exact ⟨div_pos hz (add_pos hz ha),(div_lt_one (add_pos hz ha)).mpr (lt_add_of_pos_right _ ha)⟩

theorem fraction_difference {a d l : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hh : |a*(s-l)+e| ≤ A) (hk : |d*(T-c-s)+e| ≤ B) :
    |s-d/(d+a)*T| ≤ (A+B+|a*l-d*c|)/(d+a) := by
  have hp := add_pos hd ha
  rw [le_div_iff₀' hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    mul_sub,← mul_assoc (d+a) _ T,mul_div_cancel₀ _ hp.ne']
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hk,le_abs_self (a*l-d*c),
    neg_le_abs (a*l-d*c)]

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem fraction (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u ≤ -w.d) :
    ∃ B, ∀ᶠ n in atTop, ∃ s, h.Split (F n) (Z n) s ∧
      |s-share w.tuning (h.index u)*F n| ≤ B := by
  obtain ⟨A,_,hh⟩ := i.first_time hu hs
  obtain ⟨B,_,hk⟩ := i.second_time hu hs
  let a := (h.index u:ℝ)*w.rate true
  let d := w.rate false
  refine ⟨(A+B+|a*P.L-d*(P.p.lag w+P.L)|)/(d+a),?_⟩
  filter_upwards [i.splits hu hs,hh,hk] with n hn h₁ h₂
  obtain ⟨s,j⟩ := hn
  have ht := h₂ s j
  rw [finish,late,sub_sub (F n)] at ht
  exact ⟨s,j,fraction_difference (mul_pos (h.index_pos u) (h.h.roots true).1.pos)
    (h.h.roots false).1.pos (h₁ s j) ht⟩

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
