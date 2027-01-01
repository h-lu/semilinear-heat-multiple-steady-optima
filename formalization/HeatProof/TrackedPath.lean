module

public import HeatProof.WindowAbsorption

/-!
# Comparing a finite trajectory with its full-line lift through an interior cut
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

namespace Sheet
variable {d : Decay D} {δ L : ℝ} (P : Sheet d δ L) {x y : Phase}


def Orbit (S : Set ℝ) (X : ℝ → E g) := Arc D.ref S X (P.field ∘ X)

def shadow (X : ℝ → E g) (s : ℝ) : ℝ → E g :=
  fun t => P.path (coords D (X s)) (-s+t)

theorem shadow_entire (X : ℝ → E g) (s : ℝ) : P.Entire (P.shadow X s) := by
  have h := P.entire (coords D (X s))
  exact ⟨h.1.translate (-s),h.2.shift P.pos.le _⟩

@[simp] theorem shadow_center (X : ℝ → E g) (s : ℝ) :
    coords D (P.shadow X s s) = coords D (X s) := by
  rw [shadow,neg_add_cancel]
  exact P.project _

theorem shadow_bound (X Y : ℝ → E g) (s t : ℝ) :
    ‖P.shadow X s t-P.shadow Y s t‖ ≤
      2*d.coeff δ*‖coords D (X s-Y s)‖*Real.exp (δ*|t-s|) := by
  rw [map_sub,sub_eq_neg_add t s]
  exact P.path_bound (coords D (X s)) (coords D (Y s)) (-s+t)

theorem slope_nn (d : Decay D) (hδ : 0 < δ) : 0 ≤ slopeFactor d δ :=
  mul_nonneg (mul_nonneg d.cpos.le (norm_nonneg _))
    (mul_nonneg two_pos.le (zero_le_one.trans (d.coeff_large hδ)))

def strength (d : Decay D) (δ L : ℝ) := (1+slopeFactor d δ * ‖coords D‖)*L

include P in
theorem strength_le : L ≤ strength d δ L := by
  unfold strength
  exact le_mul_of_one_le_left P.nonneg (le_add_of_nonneg_right
    (mul_nonneg (slope_nn d P.pos) (norm_nonneg _)))

def Tracks (_P : Sheet d δ L) (τ : ℝ) : Prop := 0 < τ ∧ τ ≤ d.k ∧ d.localCoeff τ*strength d δ L ≤ 1/2

theorem fast_lipschitz (h : P.Entire X) (j : P.Entire Y) (t : ℝ) :
    ‖D.fast (X t-Y t)‖ ≤ strength d δ L*‖X t-Y t‖ := by
  have he := P.slope (coords D (X t)) (coords D (Y t))
  rw [P.on_sheet h t,P.on_sheet j t,← map_sub] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_left ((coords D).le_opNorm _) (mul_nonneg
    (slope_nn d P.pos) P.nonneg)).trans
  unfold strength
  linarith only [mul_nonneg P.nonneg (norm_nonneg (X t-Y t))]

theorem fast_size (h : P.Entire X) (t : ℝ) :
    ‖D.fast (X t)‖ ≤ strength d δ L*‖X t‖ := by
  simpa only [P.zero_path,Pi.zero_apply,sub_zero] using P.fast_lipschitz h (P.entire 0) t

variable {τ : ℝ}

include P in
theorem strength_small (ht : P.Tracks τ) : strength d δ L ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_right (d.local_large ht.1) (P.nonneg.trans P.strength_le)
  linarith only [ht.2.2,hh]

end Sheet

end Spectral
end HeatSelection.Switch
