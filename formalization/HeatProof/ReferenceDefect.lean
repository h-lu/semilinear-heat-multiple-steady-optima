module

public import HeatProof.ReferenceOperator

/-!
# The Picone remainder on the limiting Hamiltonian graph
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


namespace Bounds
variable {D} (b : Bounds D)

def deficit (X Y : E g) :=
  ⟪X.1,Y.2⟫_ℝ + ⟪X.2,Y.1⟫_ℝ - 2*⟪b.refPair.Q X.1,Y.1⟫_ℝ

theorem lower (h : Graph D.ref X Y) :
    ‖cut (du_le_dx D.hg) (X.2-b.refPair.Q X.1)‖^2 +
      2*b.bottom*‖X.1-greenMap D.hg (b.potential X.1)‖^2 ≤ b.deficit X Y := by
  have ha := first_eq h
  rw [ContinuousLinearMap.id_apply] at ha
  have hl := Picone.lower D.hg b.pos b.refPair.floor b.refPair.lower b.ground.diagonal
    ((show Diagonal D.mulN from ⟨_,D.mulN_ae⟩).smul D.threshold) b.refPair.diag b.ground.graph
    (by rw [b.refPair.apply];exact D.P_graph) ha
  have hi := (mul_le_mul_of_nonneg_left (b.ground.residual D.hg ha)
    (mul_pos two_pos b.low_pos).le).trans hl
  have hb (x : H g) : ⟪b.refPair.Q x,b.potential x⟫_ℝ =
      ‖cut (du_le_dx D.hg) (b.refPair.Q x)‖^2 := inside_inner D.hg _
  have hf : X.1-(X.1+Y.1-inside D.hg X.2) = inside D.hg X.2-Y.1 := by abel
  rw [smul_apply,real_inner_smul_right,hb,hf] at hi
  have he := energy (Diagonal.id _) h
  rw [neg_apply,smul_apply,inner_neg_right,real_inner_smul_right] at he
  rw [inner_sub_right,real_inner_comm (inside D.hg X.2),inside,ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,inject_inner] at hi
  rw [map_sub,norm_sub_sq_real,deficit]
  linarith only [hi,he]

theorem nonnegative (h : Graph D.ref X Y) : 0 ≤ b.deficit X Y :=
  (add_nonneg (sq_nonneg _) (mul_nonneg (mul_pos two_pos b.low_pos).le (sq_nonneg _))).trans
    (b.lower h)

theorem null (h : Graph D.ref X Y) (he : b.deficit X Y ≤ 0) : Y.1 = 0 := by
  have hh := (b.lower h).trans he
  have hf := sq_eq_zero_iff.mp (((le_add_of_nonneg_right
    (mul_nonneg (mul_pos two_pos b.low_pos).le (sq_nonneg _))).trans hh).antisymm (sq_nonneg _))
  have hi := norm_eq_zero.mp hf
  rw [map_sub,sub_eq_zero] at hi
  have hn := nonpos_of_mul_nonpos_right
    ((le_add_of_nonneg_left (sq_nonneg _)).trans hh) (mul_pos two_pos b.low_pos)
  have hz := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hn.antisymm (sq_nonneg _))))
  have hd := (green_iff D.hg).mp hz.symm
  have ha := first_eq h
  have hu : inside D.hg X.2 = b.potential X.1 := congrArg (inject D.hg) hi
  rw [ContinuousLinearMap.id_apply,hu] at ha
  exact add_eq_left.mp (sub_left_inj.mp (ha.unique hd))

end Bounds
end Datum
end HeatSelection.Switch
