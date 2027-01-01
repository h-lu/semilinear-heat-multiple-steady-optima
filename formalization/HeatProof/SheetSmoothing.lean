module

public import HeatProof.ArcSmoothing

/-!
# The complementary and central solutions in spatial supremum norm
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

variable {δ M K : ℝ} {u v p q : ℝ → ℝ}


theorem ExpBound.near (h : ExpBound δ R X) (hδ : 0 ≤ δ)
    (hr : r ∈ Icc (t-1) (t+1)) :
    ‖X r‖ ≤ R*Real.exp δ*Real.exp (δ*|t|) := by
  have he := h.across hδ (le_refl δ) r t
  rw [mul_right_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hδ (abs_le.mpr ⟨by linarith only [hr.1],by linarith only [hr.2]⟩)))
    (mul_nonneg h.nonneg (Real.exp_pos _).le))

def supFactor (V : Mat g) (δ R M : ℝ) := smoothSize g R (‖V‖*R+M) * Real.exp δ

theorem supFactor_nonneg (V : Mat g) (δ : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ supFactor V δ R M := by
  have hn := nashFactor_pos g
  unfold supFactor smoothSize
  positivity

theorem Arc.growth_sup (h : Arc V univ X f) (hg : Allowed g)
    (hδ : 0 ≤ δ) (hx : ExpBound δ R X) (hf : ExpBound δ M f) (t : ℝ) :
    PairBound (X t) (supFactor V δ R M * Real.exp (δ*|t|)) := by
  have hh := h.window_sup (t := t) hg (subset_univ _)
    (mul_nonneg (mul_nonneg hx.nonneg (Real.exp_pos _).le) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hf.nonneg (Real.exp_pos _).le) (Real.exp_pos _).le)
    (fun _ hr => hx.near hδ hr) (fun _ hr => hf.near hδ hr)
  apply hh.mono
  unfold supFactor smoothSize
  exact le_of_eq (by ring)

namespace Sheet
variable {d : Decay D} {L : ℝ} (P : Sheet d δ L) {x y : Phase}

def smoothFactor (d : Decay D) (δ : ℝ) :=
  supFactor D.ref δ (2*d.coeff δ) (2*d.coeff δ)

include P in
theorem small_one : L ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_right (d.coeff_large P.pos) P.nonneg
  linarith only [hh,P.small]

theorem path_sup (x y : Phase) (t : ℝ) :
    PairBound (P.path x t-P.path y t) (smoothFactor d δ*‖x-y‖*Real.exp (δ*|t|)) := by
  have hx := P.path_bound x y
  have hf := (P.path_force x y).mono (mul_le_of_le_one_left hx.nonneg P.small_one)
  have he := ((P.entire x).1.sub (P.entire y).1).growth_sup D.hg P.pos.le hx hf t
  apply he.mono
  unfold smoothFactor supFactor smoothSize
  exact le_of_eq (by ring)

theorem lift_sup (x y : Phase) : PairBound (P.lift x-P.lift y) (smoothFactor d δ*‖x-y‖) := by
  simpa only [abs_zero,mul_zero,Real.exp_zero,mul_one,lift] using P.path_sup x y 0

theorem lift_size (x : Phase) : PairBound (P.lift x) (smoothFactor d δ*‖x‖) := by
  simpa only [P.lift_zero,sub_zero] using P.lift_sup x 0

end Sheet

end Spectral
end HeatSelection.Switch
