module

public import HeatProof.LocalizedWells

/-!
# Identification of the tangent generator with the two pole problems
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {a δ : ℝ} {d : Decay D} {X Y : E g}


theorem operator_eq (i : Bool) (ha : 0 ≤ a) (hu : BoundedBy (w.site i) a)
    (hv : BoundedBy (w.shifted i) 1) :
    D.ref+w.params.jac ha (w.point i) = w.V i := by
  apply ContinuousLinearMap.ext
  intro Z
  rw [add_apply,w.params.jac_eq ha hu hv,ref,V,frame,blocks_apply,blocks_apply,
    w.M_local i hv,w.Q_local,w.Q_local]
  simp only [point,params,neg_apply,smul_apply,ContinuousLinearMap.id_apply,
    Prod.mk_add_mk,smul_add]
  congr 1 <;> abel

structure Fitted (d : Decay D) (a δ : ℝ) : Prop extends w.params.Valid d a δ where
  contains : PairBound (w.point true) a

namespace Fitted
variable {w} (h : Fitted w d a δ)

include h in
theorem both (i : Bool) : PairBound (w.point i) a := by
  cases i
  · have hh : BoundedBy (0 : H g) a := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ he
      rw [he,Pi.zero_apply,abs_zero]
      exact h.positive.le
    exact ⟨hh,hh⟩
  exact h.contains

def center (w : D.Well) (i : Bool) := coords D (w.point i)

abbrev graph := h.toValid.sheet
abbrev derivative := h.toValid.jet

theorem field (i : Bool) : h.graph.field (w.point i) = w.params.force (w.point i) :=
  h.toValid.agree (h.both i)

theorem steady (i : Bool) : Graph D.ref (w.point i) (-h.graph.field (w.point i)) := by
  rw [h.field]
  exact w.point_graph _

theorem lift (i : Bool) : h.graph.lift (center w i) = w.point i := h.graph.stationary (h.steady i)

theorem reduced (i : Bool) : h.graph.reduced (center w i) = 0 := h.graph.fixed (h.steady i)

theorem generator (i : Bool) : D.ref+h.derivative.J (h.graph.lift (center w i)) = w.V i := by
  rw [h.lift]
  exact w.operator_eq i h.positive.le (h.both i).1 ((h.both i).2.mono h.unit)

end Fitted

end Datum.Well
end HeatSelection.Switch
