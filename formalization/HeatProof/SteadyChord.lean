module

public import HeatProof.SheetArea

/-!
# The straight chord through both equilibria in the Dirichlet graph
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


def chord (z : ℝ) := z • w.pair
def residual (z : ℝ) := w.params.force (w.chord z)-(z/w.d) • w.params.force (w.point true)

@[simp] theorem chord_zero : w.chord 0 = 0 := zero_smul _ _
@[simp] theorem chord_end : w.chord w.d = w.point true := w.point_scale.symm

theorem chord_ratio (z : ℝ) : w.chord z = (z/w.d) • w.point true := by
  rw [w.point_scale,smul_smul,div_mul_cancel₀ _ w.d_pos.ne']
  rfl

theorem chord_dynamics (z : ℝ) : w.params.Dynamics (w.chord z) (w.residual z) := by
  have he := (w.point_graph true).smul (z/w.d)
  rw [Params.Dynamics,residual,sub_right_comm,sub_self,zero_sub,w.chord_ratio,← smul_neg]
  exact he

theorem residual_left (z : ℝ) : (w.residual z).1 =
    w.ε • ((z/w.d) • Shape w.a-Shape ((z/w.d) • w.a)) := by
  rw [residual,w.chord_ratio,point_true,Params.force,Params.force]
  simp only [params,Prod.fst_sub,Prod.smul_fst,smul_neg,smul_sub]
  rw [smul_comm,neg_sub_neg]

theorem chord_coord (z : ℝ) : w.coord (z • w.A) = z := by
  rw [coord,real_inner_smul_left,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _
    (pow_ne_zero _ (norm_ne_zero_iff.mpr w.A_ne))]

theorem chord_cost (z : ℝ) :
    w.params.hamilton (w.chord z) (w.residual z) =
      w.ε*((z/w.d)^2*⟪w.r,Shape w.a⟫_ℝ - ⟪(z/w.d) • w.r,Shape ((z/w.d) • w.a)⟫_ℝ) +
        w.l/2*(D.readout ((z/w.d) • w.a)-(z/w.d)^2*D.readout w.a) := by
  rw [Params.hamilton,w.residual_left,w.chord_ratio,point_true]
  simp only [params,Prod.smul_snd,Prod.smul_fst,map_smul,w.feedback,psi,real_inner_smul_right,
    inner_sub_right,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have ht := w.tie
  rw [Datum.readout,Datum.readout]
  rw [Datum.readout,d] at ht
  linarith only [congrArg ((z/w.d)^2 * ·) ht]

end Datum.Well
end HeatSelection.Switch
