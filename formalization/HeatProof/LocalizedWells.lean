module

public import HeatProof.LocalIdentification

/-!
# The exact equilibria and linearized blocks in the shifted variables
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


def point (i : Bool) : E g := (w.site i,w.shifted i)

@[simp] theorem point_false : w.point false = 0 := rfl
@[simp] theorem point_true : w.point true = (w.a,w.r) := rfl

theorem point_scale : w.point true = w.d • w.pair := by
  rw [point_true,pair,Prod.smul_mk,w.unscale_a,w.unscale_r]

theorem point_graph (i : Bool) :
    Graph D.ref (w.point i) (-w.params.force (w.point i)) := by
  cases i
  · have he : w.params.force 0 = 0 := by
      have h₁ : Shape (0 : H g) = 0 := shape_lip.compLp_zero _
      have h₂ : Slope (0 : H g) = 0 := slope_lip.compLp_zero _
      simp [Params.force,Params.load,h₁,h₂]
    simpa only [point_false,he,neg_zero,zero_smul] using D.axis_graph.smul 0
  have hu : inside D.hg w.r = inject D.hg w.b := congrArg (inject D.hg) w.feedback
  simp only [point_true,Graph,ref,blocks_apply,Params.force,Prod.fst_neg,Prod.snd_neg,
    params,hu,ContinuousLinearMap.id_apply,neg_apply,smul_apply,neg_neg]
  constructor
  · convert w.state_graph using 1
    abel
  convert w.adjoint_graph using 1
  change _ = w.r-w.load
  change -(D.threshold • D.mulN w.a)+w.r - -(D.threshold • D.mulN w.a-w.load) = _
  abel

theorem Q_local (i : Bool) (x : H g) :
    (w.lin i).Q x = x+w.ε • multSlope (w.site i) x := by
  apply Lp.ext
  filter_upwards [w.lin_Q i x,multSlope_ae (w.site i) x,
    Lp.coeFn_smul w.ε (multSlope (w.site i) x),Lp.coeFn_add x (w.ε • multSlope (w.site i) x)]
    with ξ he h₁ h₂ h₃
  rw [he,h₃,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₁,potentialAt]
  ring

theorem M_local (i : Bool) (hv : BoundedBy (w.shifted i) 1) (x : H g) :
    (w.lin i).M x = w.β • outside g x-w.l • D.mulN (tangent.op (w.site i) x)+
      w.ε • capOp (w.shifted i) (tangent.op (w.site i) x) := by
  let Z := tangent.op (w.site i) x
  apply Lp.ext
  filter_upwards [w.lin_M i x,hv,cap_ae (w.shifted i) Z,tangent.op_ae (w.site i) x,
    D.mulN_ae Z,outside_ae g x,Lp.coeFn_smul w.β (outside g x),Lp.coeFn_smul w.l (D.mulN Z),
    Lp.coeFn_smul w.ε (capOp (w.shifted i) Z),
    Lp.coeFn_sub (w.β • outside g x) (w.l • D.mulN Z),
    Lp.coeFn_add (w.β • outside g x-w.l • D.mulN Z) (w.ε • capOp (w.shifted i) Z)]
    with ξ he hh h₁ h₂ h₃ h₄ ha hb hc hu hw
  dsimp only [Z] at h₁ h₃ hb hc hu hw
  rw [he,weightAt,watch,hw,Pi.add_apply,hu,Pi.sub_apply,ha,hb,hc,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,h₁,h₃,h₄,
    saturate_eq hh,h₂]
  change _ = _-w.l*(D.N ξ*(bend (w.site i ξ)*x ξ))+w.ε*(w.shifted i ξ*(bend (w.site i ξ)*x ξ))
  ring

end Datum.Well
end HeatSelection.Switch
