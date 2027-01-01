module

public import HeatProof.PointwiseGraph

/-!
# The exact central equation and the Dirichlet graph of its lift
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


def reduced (x : Phase) : Phase := nilpotent x + coords D (P.field (P.lift x))

theorem reduced_eq (x : Phase) :
    P.reduced x = (x.2+D.posCoord (P.field (P.lift x)),D.velCoord (P.field (P.lift x))) := by
  change (x.2+_,0+_) = _
  rw [zero_add,coords_eq]

@[simp] theorem reduced_zero : P.reduced 0 = 0 := by simp [reduced,P.zero]

theorem reduced_cont : Continuous P.reduced :=
  nilpotent.continuous.add ((coords D).continuous.comp (P.cont.comp P.lift_cont))

theorem evolves (h : P.Entire X) (t : ℝ) :
    HasDerivAt (fun r => coords D (X r)) (P.reduced (coords D (X t))) t := by
  rw [reduced,P.on_sheet h t]
  exact h.1.phase_deriv t

theorem fixed {x : E g} (h : Graph D.ref x (-P.field x)) :
    P.reduced (coords D x) = 0 := by
  have he := P.evolves (X := fun _ => x) ⟨Arc.stationary h,Growth.constant P.pos.le _⟩ 0
  exact he.unique (hasDerivAt_const _ _)

theorem perturb_bound (x y : Phase) :
    ‖P.reduced x-P.reduced y-nilpotent (x-y)‖ ≤ ‖coords D‖*L*(2*d.coeff δ)*‖x-y‖ := by
  rw [reduced,reduced,add_sub_add_comm,← map_sub,← map_sub,add_sub_cancel_left,
    mul_assoc,mul_assoc ‖coords D‖ L]
  apply ((coords D).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left ((P.lip _ _).trans (mul_le_mul_of_nonneg_left
    (P.lift_bound _ _) P.nonneg)) (norm_nonneg _)

namespace Jet
variable {P} {A : ℝ} (j : Jet P A)

def linear (x : Phase) : Phase →L[ℝ] Phase :=
  nilpotent+(coords D).comp ((j.J (P.lift x)).comp (j.tangent x))

theorem reduced_deriv (x : Phase) : HasFDerivAt P.reduced (j.linear x) x :=
  nilpotent.hasFDerivAt.add ((coords D).hasFDerivAt.comp x (j.field_deriv x))

def vector (x : Phase) := j.tangent x (P.reduced x)

theorem vector_cont : Continuous j.vector := j.tangent_cont.clm_apply P.reduced_cont

theorem path_deriv (h : P.Entire X) (t : ℝ) :
    HasDerivAt X (j.vector (coords D (X t))) t :=
  ((j.derivative _).comp_hasDerivAt t (P.evolves h t)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => (P.on_sheet h r).symm)

theorem operator (x : Phase) :
    Graph D.ref (P.lift x) (j.vector x-P.field (P.lift x)) := by
  have hh := j.path_deriv (P.entire x) 0
  rw [show coords D (P.path x 0) = x from P.project x] at hh
  exact (P.entire x).1.point D.hg hh

theorem tangent_split (x u : Phase) :
    ‖j.tangent x u-embed D u‖ ≤ slopeFactor d δ * L * ‖u‖ := by
  have hh := j.tangent_fast x u
  rwa [D.fast_eq,← embed_coords,j.tangent_project] at hh

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
