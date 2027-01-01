module

public import HeatProof.ChordRemainder

/-!
# Projection of a near equilibrium onto the invariant graph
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


variable {Z R : E g}

theorem defect_lift (he : Graph D.ref Z (R-P.field Z)) :
    ‖P.lift (coords D Z)-Z‖ ≤ 2*d.coeff δ*‖R‖ := by
  have hu := P.entire (coords D Z)
  have hv : Arc D.ref univ (fun _ => Z) (fun _ => P.field Z-R) :=
    Arc.stationary (by rw [neg_sub];exact he)
  have hc : coords D (P.lift (coords D Z)-Z) = 0 := by rw [map_sub,P.project,sub_self]
  have hh := (coordinates_le D _).mp (show ‖coords D (P.lift (coords D Z)-Z)‖ ≤ ‖R‖ by
    rw [hc,norm_zero];exact norm_nonneg _)
  have hf (t : ℝ) : ‖P.field (P.path (coords D Z) t)-(P.field Z-R)‖ ≤
      L*‖P.path (coords D Z) t-Z‖+‖R‖*Real.exp (δ*|t|) := by
    rw [show P.field (P.path (coords D Z) t)-(P.field Z-R) =
      P.field (P.path (coords D Z) t)-P.field Z+R by abel]
    exact (norm_add_le _ _).trans (add_le_add (P.lip _ _) (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg P.pos.le (abs_nonneg _)))))
  have hj := d.compare (R := ‖R‖) P.pos P.rate P.nonneg P.small hu.1 hu.2 hv
    (Growth.constant P.pos.le Z) hh.1 hh.2 hf
  exact hj.at_zero

theorem reduced_formula (he : Graph D.ref Z (R-P.field Z)) :
    P.reduced (coords D Z) = coords D (R+(P.field (P.lift (coords D Z))-P.field Z)) := by
  have hh : coords D (R-P.field Z) = nilpotent (coords D Z) :=
    Prod.ext (D.split_graph he).1 (D.split_graph he).2
  rw [reduced,← hh,← map_add,sub_add_eq_add_sub,add_sub_assoc]

theorem reduced_residual (he : Graph D.ref Z (R-P.field Z)) :
    ‖P.reduced (coords D Z)‖ ≤ 2*‖coords D‖*‖R‖ := by
  rw [P.reduced_formula he]
  apply ((coords D).le_opNorm _).trans
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  have hh := (P.lip _ _).trans (mul_le_mul_of_nonneg_left (P.defect_lift he) P.nonneg)
  linarith only [hh,mul_le_mul_of_nonneg_right P.small (norm_nonneg R)]

theorem Jet.vector_residual {P : Sheet d δ L} {A : ℝ} (j : Jet P A)
    (he : Graph D.ref Z (R-P.field Z)) :
    ‖j.vector (coords D Z)‖ ≤ 4*d.coeff δ*‖coords D‖*‖R‖ := by
  have hk := zero_le_one.trans (d.coeff_large P.pos)
  apply ((j.tangent _).le_opNorm _).trans
  exact (mul_le_mul (j.tangent_bound _) (P.reduced_residual he) (norm_nonneg _)
    (by positivity)).trans (le_of_eq (by ring))

end Sheet

end Spectral
end HeatSelection.Switch
