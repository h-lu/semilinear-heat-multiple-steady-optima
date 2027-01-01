module

public import HeatProof.CentralSheet

/-!
# Lipschitz and small-slope bounds for the invariant graph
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


theorem zero_path : P.path 0 = 0 := by
  have he : Graph D.ref (0 : E g) (-P.field 0) := by
    simpa [P.zero] using D.axis_graph.smul 0
  apply P.unique (P.entire _) ⟨Arc.stationary he,Growth.constant P.pos.le _⟩
  simpa only [Pi.zero_apply,map_zero,lift] using P.project 0

@[simp] theorem lift_zero : P.lift 0 = 0 := by simp [lift,P.zero_path]

theorem distance (h : P.Entire X) (j : P.Entire Y) :
    ExpBound δ (2*d.coeff δ*‖coords D (X 0)-coords D (Y 0)‖) (X-Y) := by
  have he := (coordinates_le D (X 0-Y 0)).mp
    (show ‖coords D (X 0-Y 0)‖ ≤ ‖coords D (X 0)-coords D (Y 0)‖ by rw [map_sub])
  exact d.compare P.pos P.rate P.nonneg P.small h.1 h.2 j.1 j.2 he.1 he.2
    (fun t => (P.lip _ _).trans (le_add_of_nonneg_right (by positivity)))

theorem path_bound (x y : Phase) :
    ExpBound δ (2*d.coeff δ*‖x-y‖) (P.path x-P.path y) := by
  have h : ∀ z, coords D (P.path z 0) = z := P.project
  simpa only [h] using P.distance (P.entire x) (P.entire y)

theorem lift_bound (x y : Phase) : ‖P.lift x-P.lift y‖ ≤ 2*d.coeff δ*‖x-y‖ :=
  (P.path_bound x y).at_zero

theorem lift_cont : Continuous P.lift :=
  (LipschitzWith.of_dist_le_mul (f := P.lift)
    (K := ⟨2*d.coeff δ,mul_nonneg two_pos.le (zero_le_one.trans (d.coeff_large P.pos))⟩)
    (by intro x y;rw [dist_eq_norm,dist_eq_norm]; exact P.lift_bound x y)).continuous

theorem path_force (x y : Phase) :
    ExpBound δ (L*(2*d.coeff δ*‖x-y‖)) ((P.field ∘ P.path x)-(P.field ∘ P.path y)) := by
  intro r
  rw [mul_assoc]
  exact (P.lip _ _).trans (mul_le_mul_of_nonneg_left (P.path_bound x y r) P.nonneg)

theorem fast_bound (x y : Phase) :
    ExpBound δ (d.C*(‖D.fast‖*(L*(2*d.coeff δ*‖x-y‖))))
      (fun t => D.fast (P.path x t-P.path y t)) :=
  d.projected P.pos.le P.rate ((P.entire x).1.sub (P.entire y).1)
    (P.path_bound x y).growth (P.path_force x y)

def slopeFactor (d : Decay D) (δ : ℝ) : ℝ := d.C*‖D.fast‖*(2*d.coeff δ)

theorem slope (x y : Phase) :
    ‖D.fast (P.lift x-P.lift y)‖ ≤ slopeFactor d δ * L * ‖x-y‖ := by
  apply (P.fast_bound x y).at_zero.trans
  unfold slopeFactor
  exact le_of_eq (by ring)

theorem deviation (x y : Phase) :
    ‖P.lift x-P.lift y-embed D (x-y)‖ ≤ slopeFactor d δ * L * ‖x-y‖ := by
  have hh := P.slope x y
  rwa [D.fast_eq,← embed_coords,map_sub (coords D),P.project,P.project] at hh

end Sheet

end Spectral
end HeatSelection.Switch
