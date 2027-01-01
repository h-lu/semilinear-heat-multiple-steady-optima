module

public import HeatProof.CentralPlane

/-!
# Removing the stationary direction in the Picone estimate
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


def transverse : Mat g := 1-D.read.smulRight D.axisPair

theorem transverse_eq (X : E g) : D.transverse X = X-D.read X • D.axisPair := rfl

theorem read_formula (X : E g) : D.read X = ⟪X.1,D.Y⟫_ℝ / ‖D.Y‖^2 := by
  rw [D.read_eq,symp,marker,real_inner_smul_right,inner_zero_right,sub_zero,div_eq_inv_mul]

theorem transverse_orth (X : E g) : ⟪(D.transverse X).1,D.Y⟫_ℝ = 0 := by
  rw [D.transverse_eq,Prod.fst_sub,Prod.smul_fst,axisPair,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,D.read_formula,div_mul_cancel₀ _ (pow_ne_zero _
      (norm_ne_zero_iff.mpr D.Y_ne)),sub_self]

theorem transverse_graph (h : Graph D.ref X Y) : Graph D.ref (D.transverse X) Y := by
  simpa only [D.transverse_eq,smul_zero,sub_zero] using h.sub (D.axis_graph.smul (D.read X))

theorem recover (h : D.IsFast X) : D.fast (D.transverse X) = X := by
  rw [D.transverse_eq,map_sub,map_smul,D.fast_axis,smul_zero,sub_zero,D.fast_fixed h]

namespace Bounds
variable {D} (b : Bounds D)

theorem deficit_transverse (h : Graph D.ref X Y) :
    b.deficit (D.transverse X) Y = b.deficit X Y := by
  have he := D.ref_sym D.axis_graph h
  rw [symp_zero,symp,axisPair] at he
  simp only [deficit,D.transverse_eq,axisPair,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,map_sub,map_smul,b.refPair.apply,inner_sub_left,
    real_inner_smul_left]
  rw [sub_eq_zero.mp he]
  ring

theorem read_derivative (h : Graph D.ref X Y) :
    D.read Y = ⟪cut (du_le_dx D.hg) (X.2-b.refPair.Q X.1),cut (du_le_dx D.hg) D.Y⟫_ℝ / ‖D.Y‖^2 := by
  have he := (first_eq h).symm_inner D.Y_graph
  rw [ContinuousLinearMap.id_apply,inner_sub_left,inner_add_left,inner_sub_right,
    inside,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,inject_inner,
    real_inner_comm (inject _ _) X.1,inject_inner,real_inner_comm _ D.first] at he
  have ha : ⟪cut (du_le_dx D.hg) (b.refPair.Q X.1),cut (du_le_dx D.hg) D.Y⟫_ℝ =
      ⟪cut (du_le_dx D.hg) X.1,D.first⟫_ℝ := by
    rw [← inject_inner D.hg]
    change ⟪inside D.hg (b.refPair.Q X.1),D.Y⟫_ℝ = _
    rw [← show b.potential X.1 = inside D.hg (b.refPair.Q X.1) from rfl,
      b.ground.diagonal.symm,potential,ContinuousLinearMap.comp_apply,b.refPair.apply,inside,
      ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
      D.P_control,real_inner_comm,inject_inner,real_inner_comm]
  rw [D.read_formula,map_sub,inner_sub_left,ha]
  congr 1
  linarith only [he]

end Bounds

end Datum
end HeatSelection.Switch
