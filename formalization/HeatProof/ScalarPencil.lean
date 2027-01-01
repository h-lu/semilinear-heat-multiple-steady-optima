module

public import HeatProof.RankOneShift

/-!
# Real scalar reduction and the generalized vector
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


def branch (V : Mat g) (s : ℝ) := D.resolvent V s D.marker
def scalar (V : Mat g) (s : ℝ) := 1-D.read (D.branch V s)
def slopeVector (V : Mat g) (s t : ℝ) := D.resolvent V s (D.branch V t)
def curvature (V : Mat g) (s t : ℝ) := symp (D.branch V s) (D.slopeVector V s t)

def conjugate := D.slopeVector D.ref 0 0
def inertia := D.curvature D.ref 0 0

theorem branch_ref : D.branch D.ref 0 = D.axisPair := by
  apply Eq.symm
  refine D.ok_ref.solve.mp ?_
  rw [D.read_axis,one_smul,sub_self,zero_smul,add_zero]
  exact D.axis_graph

theorem scalar_ref : D.scalar D.ref 0 = 0 := by rw [scalar,D.branch_ref,D.read_axis,sub_self]

theorem conjugate_graph : Graph D.ref D.conjugate D.axisPair := by
  have hh : Graph D.ref D.conjugate
      (D.axisPair-D.read D.conjugate • D.marker+ (0:ℝ) • D.conjugate) := by
    apply D.ok_ref.solve.mpr
    rw [conjugate,slopeVector,D.branch_ref]
  rw [zero_smul,add_zero] at hh
  have he := D.ref_sym D.axis_graph hh
  rw [symp_sub,symp_self,symp_smul,← D.read_eq,D.read_axis,mul_one,symp_zero,
    zero_sub,neg_eq_zero] at he
  rwa [he,zero_smul,sub_zero] at hh

theorem inertia_pos : 0 < D.inertia := by
  rw [inertia,curvature,D.branch_ref]
  exact generalized_pos D.conjugate_graph

theorem cont_branch (h : D.OK V s) :
    ContinuousAt (fun p : Mat g × ℝ => D.branch p.1 p.2) (V,s) :=
  (D.cont_resolvent h).clm_apply continuousAt_const

theorem cont_scalar (h : D.OK V s) :
    ContinuousAt (fun p : Mat g × ℝ => D.scalar p.1 p.2) (V,s) :=
  continuousAt_const.sub (D.read.continuous.continuousAt.comp (D.cont_branch h))

variable {D}

theorem OK.branch_graph (h : D.OK V s) :
    Graph V (D.branch V s) (D.scalar V s • D.marker+s • D.branch V s) := by
  rw [scalar,sub_smul,one_smul]
  exact h.solve.mpr rfl

theorem OK.divide (h : D.OK V s) (k : D.OK V t) :
    D.branch V t-D.branch V s = (t-s) • D.slopeVector V s t := by
  have hh := k.branch_graph.sub h.branch_graph
  unfold slopeVector
  rw [← map_smul]
  apply h.solve.mp
  rw [map_sub]
  convert hh using 1
  unfold scalar
  simp only [sub_smul,one_smul,smul_sub]
  abel

theorem OK.kernel (h : D.OK V s) (he : Graph V X (s • X)) :
    X = D.read X • D.branch V s := by
  unfold branch
  rw [← map_smul]
  apply h.solve.mp
  rwa [sub_self,zero_add]

end Datum
end HeatSelection.Switch
