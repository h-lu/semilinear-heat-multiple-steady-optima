module

public import HeatProof.LocalizedData

/-!
# Identification of the actual vector field inside the cutoff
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
namespace Datum.Params
variable {D : Datum g} (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}


theorem curved_field (u : H g) : curved.field u = Shape u := by
  apply Lp.ext
  filter_upwards [curved.val_ae u,Shape_ae u] with ξ h k using h.trans k.symm

theorem curved_op (u : H g) : curved.op u = multSlope u := by
  ext1 y
  apply Lp.ext
  filter_upwards [curved.op_ae u y,multSlope_ae u y] with ξ h k using h.trans k.symm

theorem capped_field {u : H g} (hu : BoundedBy u 1) : capped.field u = u := by
  apply Lp.ext
  filter_upwards [capped.val_ae u,hu] with ξ he hξ
  exact he.trans (saturate_eq hξ)

theorem capped_op {u : H g} (hu : BoundedBy u 1) (v : H g) : capped.op u v = v := by
  apply Lp.ext
  filter_upwards [capped.op_ae u v,hu] with ξ he hξ
  rw [he,show capped.grad _ = 1 from ramp_eq hξ,one_mul]

theorem defect_field {u : H g} (ha : 0 ≤ a) (hu : BoundedBy u a) :
    (softened ha).field u = u-Slope u := by
  apply Lp.ext
  filter_upwards [(softened ha).val_ae u,hu,Slope_ae u,Lp.coeFn_sub u (Slope u)] with ξ he hξ hs hw
  rw [he,hw,Pi.sub_apply,hs]
  exact defect_eq hξ

theorem defect_op {u : H g} (ha : 0 ≤ a) (hu : BoundedBy u a) (v : H g) :
    (softened ha).op u v = v-tangent.op u v := by
  apply Lp.ext
  filter_upwards [(softened ha).op_ae u v,hu,tangent.op_ae u v,Lp.coeFn_sub v (tangent.op u v)]
    with ξ he hξ hs hw
  rw [he,hw,Pi.sub_apply,hs]
  change (1-bend (clamp a _))*_ = _-bend _*_
  rw [clamp_eq hξ,sub_mul,one_mul]

theorem local_eq (ha : 0 ≤ a) (hu : BoundedBy X.1 a) (hv : BoundedBy X.2 1) :
    p.localForce ha X = p.force X := by
  change (-p.ε • curved.field X.1,
    p.adjust X.1+p.l • D.mulN ((softened ha).field X.1)+p.ε • prodTerm X) = _
  rw [force,load,curved_field,neg_smul,defect_field ha hu,prodTerm,capped_field hv,
    adjust,add_apply,smul_apply,smul_apply,sub_smul,map_sub,smul_sub]
  congr 1
  abel

theorem jac_eq (ha : 0 ≤ a) (hu : BoundedBy X.1 a) (hv : BoundedBy X.2 1) (Z : E g) :
    p.jac ha X Z =
    (-(p.ε • multSlope X.1 Z.1),D.threshold • D.mulN Z.1 + p.β • outside g Z.1 -
      p.l • D.mulN (tangent.op X.1 Z.1) +
      p.ε • (capOp X.2 (tangent.op X.1 Z.1)+multSlope X.1 Z.2)) := by
  change (-p.ε • curved.op X.1 Z.1,
    p.adjust Z.1+p.l • D.mulN ((softened ha).op X.1 Z.1)+p.ε • prodGrad X Z) = _
  rw [curved_op,neg_smul,defect_op ha hu,grad_eq,capped_op hv,adjust,add_apply,
    smul_apply,smul_apply,sub_smul,map_sub,smul_sub]
  congr 1
  abel

theorem Valid.agree {p : Params D} (h : p.Valid d a δ) (hx : PairBound X a) :
    h.sheet.field X = p.force X := p.local_eq h.positive.le hx.1 (hx.2.mono h.unit)

end Datum.Params
end HeatSelection.Switch
