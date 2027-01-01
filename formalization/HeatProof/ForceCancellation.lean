module

public import HeatProof.SymplecticFlux

/-!
# Cancellation of the first variation in the symplectic pairing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Params
variable {D : Datum g} (p : Params D) {S I : Set ℝ} {X Z : ℝ → E g} {x y : E g} {s t T K : ℝ}

open Local
variable {A R M a b c r : ℝ} {z v u : E g} {Y : ℝ → E g}


theorem ref_cancel (D : Datum g) (x y : E g) : symp (D.ref x) y+symp x (D.ref y) = 0 := by
  have hi : Diagonal (inside D.hg) := ⟨_,inside_ae _⟩
  have hm : Diagonal D.mulN := ⟨_,D.mulN_ae⟩
  simp only [Datum.ref,blocks_apply,symp,ContinuousLinearMap.id_apply,neg_apply,smul_apply,
    inner_sub_left,inner_add_left,inner_neg_left,inner_sub_right,inner_add_right,inner_neg_right,
    real_inner_smul_left,real_inner_smul_right,hi.symm,hm.symm]
  ring

theorem jac_cancel (ha : 0 ≤ a) (hx : BoundedBy z.1 a) (hy : BoundedBy z.2 1)
    (x y : E g) : symp (p.jac ha z x) y+symp x (p.jac ha z y) = 0 := by
  have hs : Diagonal (multSlope z.1) := ⟨_,multSlope_ae _⟩
  have hm : Diagonal D.mulN := ⟨_,D.mulN_ae⟩
  have ho : Diagonal (outside g) := ⟨_,outside_ae _⟩
  have ht : Diagonal (tangent.op z.1) := ⟨_,tangent.op_ae _⟩
  have hc : Diagonal (capOp z.2) := ⟨_,cap_ae _⟩
  have hk (x y : H g) : ⟪capOp z.2 (tangent.op z.1 x),y⟫_ℝ =
      ⟪x,capOp z.2 (tangent.op z.1 y)⟫_ℝ := (hc.comp ht).symm _ _
  simp only [p.jac_eq ha hx hy,symp,inner_sub_left,inner_add_left,inner_neg_left,inner_sub_right,
    inner_add_right,inner_neg_right,real_inner_smul_left,real_inner_smul_right,hs.symm,ho.symm,
    hk,hm.symm,ht.symm,hm.comm ht]
  ring

end Datum.Params
end HeatSelection.Switch
