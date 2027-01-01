module

public import HeatProof.SheetSmoothing
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The variational equation on an invariant graph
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


/-- A linearization in spatial sup norm. No Fréchet derivative of a pointwise
nonlinearity on all of the state Hilbert space is required. -/
structure Jet (P : Sheet d δ L) (A : ℝ) where
  J : E g → Mat g
  nonneg : 0 ≤ A
  bounded : ∀ z, ‖J z‖ ≤ L
  change : ∀ ⦃z w R⦄, PairBound (z-w) R → ‖J z-J w‖ ≤ A*R
  remain : ∀ ⦃z w R⦄, PairBound (z-w) R →
    ‖P.field z-P.field w-J w (z-w)‖ ≤ A*R*‖z-w‖
  twice : 2*δ ≤ d.k
  small : d.coeff (2*δ)*L ≤ 1/2

namespace Jet
variable {P} {A : ℝ} (j : Jet P A)

theorem apply_bound (z h : E g) : ‖j.J z h‖ ≤ L*‖h‖ :=
  ((j.J z).le_opNorm h).trans (mul_le_mul_of_nonneg_right (j.bounded z) (norm_nonneg h))

include P in
theorem smooth_nn : 0 ≤ smoothFactor d δ := by
  have hm := mul_nonneg two_pos.le (zero_le_one.trans (d.coeff_large P.pos))
  exact supFactor_nonneg D.ref δ hm hm

theorem lift_cont : Continuous (fun z => j.J (P.lift z)) := by
  apply LipschitzWith.continuous (K := ⟨A*smoothFactor d δ,mul_nonneg j.nonneg (smooth_nn (P := P))⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖j.J (P.lift x)-j.J (P.lift y)‖ ≤ A*smoothFactor d δ*‖x-y‖
  rw [mul_assoc]
  exact j.change (P.lift_sup x y)

theorem path_cont (x : Phase) : Continuous (fun t => j.J (P.path x t)) := by
  have hc := continuousOn_univ.mp (P.entire x).1.cont
  simpa only [Function.comp_def,P.on_sheet (P.entire x)] using j.lift_cont.comp
    ((coords D).continuous.comp hc)

def source (x : Phase) (X : ℝ → E g) := fun t => j.J (P.path x t) (X t)

structure Jacobi (x y : Phase) (X : ℝ → E g) : Prop where
  arc : Arc D.ref univ X (j.source x X)
  growth : Growth δ X
  coord : coords D (X 0) = y

theorem existence (x y : Phase) : ∃ X, j.Jacobi x y X := by
  obtain ⟨X,hX,hg,hq,hv⟩ := d.weighted_map (G := fun t => j.J (P.path x t))
    P.pos P.rate P.nonneg (P.small.trans_lt (by norm_num))
    (fun _ hh => (j.path_cont x).clm_apply hh)
    (by simp only [map_zero]; exact Growth.constant P.pos.le _)
    (by intro t a b;rw [← map_sub];exact j.apply_bound _ _) y.1 y.2
  exact ⟨X,hX,hg,Prod.ext hq hv⟩

def variation (x y : Phase) := (j.existence x y).choose

theorem linearized (x y : Phase) : j.Jacobi x y (j.variation x y) := (j.existence x y).choose_spec

theorem determined (h : j.Jacobi x y X) (k : j.Jacobi x y Y) : X = Y := by
  have he := h.coord.trans k.coord.symm
  apply d.determined P.pos P.rate P.nonneg P.small h.arc h.growth k.arc k.growth
    (congrArg Prod.fst he) (congrArg Prod.snd he)
  intro t
  unfold source
  rw [← map_sub]
  exact j.apply_bound _ _

theorem estimate (x y : Phase) : ExpBound δ (2*d.coeff δ*‖y‖) (j.variation x y) := by
  have h := j.linearized x y
  have he := (coordinates_le _ _).mp (show ‖coords D (j.variation x y 0)‖ ≤ ‖y‖ by rw [h.coord])
  exact d.absorb P.pos P.rate P.nonneg P.small h.arc h.growth he.1 he.2
    (fun _ => (j.apply_bound _ _).trans (le_add_of_nonneg_right (by positivity)))

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
