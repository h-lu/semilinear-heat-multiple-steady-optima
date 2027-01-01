module

public import HeatProof.CyclePrice

/-!
# Reference projection and its complementary Dirichlet graph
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


theorem axis_conjugate : symp D.axisPair D.conjugate = D.inertia := by
  rw [inertia,curvature,D.branch_ref,conjugate]

theorem read_conjugate : D.read D.conjugate = 0 := by
  have h := D.ok_ref.solve.mpr (show D.conjugate = D.resolvent D.ref 0 D.axisPair from by
    rw [conjugate,slopeVector,D.branch_ref])
  rw [zero_smul,add_zero] at h
  have he := D.conjugate_graph.unique h
  have ht := sub_eq_self.mp he.symm
  exact (smul_eq_zero.mp ht).resolve_right (fun hz => by
    simpa only [D.read_eq,hz,symp_zero,zero_ne_one] using D.read_axis)

def posCoord : E g →L[ℝ] ℝ := -(D.inertia⁻¹ • dual D.conjugate)
def velCoord : E g →L[ℝ] ℝ := D.inertia⁻¹ • dual D.axisPair
def center : Mat g := D.posCoord.smulRight D.axisPair + D.velCoord.smulRight D.conjugate
def fast : Mat g := 1 - D.center

theorem pos_eq (X : E g) : D.posCoord X = symp X D.conjugate / D.inertia := by
  rw [posCoord,neg_apply,smul_apply,smul_eq_mul,dual_apply,symp_skew,mul_neg,neg_neg,div_eq_inv_mul]

theorem vel_eq (X : E g) : D.velCoord X = symp D.axisPair X / D.inertia := by
  rw [velCoord,smul_apply,smul_eq_mul,dual_apply,div_eq_inv_mul]

theorem center_eq (X : E g) :
    D.center X = D.posCoord X • D.axisPair + D.velCoord X • D.conjugate := rfl

theorem fast_eq (X : E g) : D.fast X = X - D.center X := rfl

@[simp] theorem pos_axis : D.posCoord D.axisPair = 1 := by
  rw [D.pos_eq,D.axis_conjugate,div_self D.inertia_pos.ne']

@[simp] theorem vel_axis : D.velCoord D.axisPair = 0 := by rw [D.vel_eq,symp_self,zero_div]
@[simp] theorem pos_conj : D.posCoord D.conjugate = 0 := by rw [D.pos_eq,symp_self,zero_div]
@[simp] theorem vel_conj : D.velCoord D.conjugate = 1 := by
  rw [D.vel_eq,D.axis_conjugate,div_self D.inertia_pos.ne']

@[simp] theorem fast_axis : D.fast D.axisPair = 0 := by simp [fast_eq,center_eq]
@[simp] theorem fast_conj : D.fast D.conjugate = 0 := by simp [fast_eq,center_eq]
@[simp] theorem pos_fast (X : E g) : D.posCoord (D.fast X) = 0 := by simp [fast_eq,center_eq]
@[simp] theorem vel_fast (X : E g) : D.velCoord (D.fast X) = 0 := by simp [fast_eq,center_eq]

def IsFast (X : E g) := D.posCoord X = 0 ∧ D.velCoord X = 0

theorem fast_fixed (h : D.IsFast X) : D.fast X = X := by simp [fast_eq,center_eq,h.1,h.2]

theorem split_graph (h : Graph D.ref X Y) :
    D.posCoord Y = D.velCoord X ∧ D.velCoord Y = 0 := by
  rw [D.pos_eq,D.vel_eq,D.vel_eq,symp_skew Y D.conjugate,D.ref_sym D.conjugate_graph h,
    symp_skew X D.axisPair,D.ref_sym D.axis_graph h,symp_zero,zero_div,neg_neg]
  exact ⟨rfl,rfl⟩

theorem center_graph (X : E g) : Graph D.ref (D.center X) (D.velCoord X • D.axisPair) := by
  simpa only [smul_zero,zero_add,D.center_eq] using (D.axis_graph.smul (D.posCoord X)).add
    (D.conjugate_graph.smul (D.velCoord X))

theorem fast_graph (h : Graph D.ref X Y) : Graph D.ref (D.fast X) (D.fast Y) := by
  have he := D.split_graph h
  rw [D.fast_eq,D.fast_eq,D.center_eq Y,he.1,he.2,zero_smul,add_zero]
  exact h.sub (D.center_graph _)

end Datum
end HeatSelection.Switch
