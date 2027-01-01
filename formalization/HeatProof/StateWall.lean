module

public import HeatProof.AxisWalls

/-!
# Convergence at the boundary scale for the state of a nonzero tie
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


namespace Well

theorem feedback_unit (w : D.Well) : cut (du_le_dx D.hg) w.R = w.u := by
  rw [R,map_smul,w.feedback,u]

theorem unit_sup_shape (w : D.Well) : BoundedBy w.H₂ (size g) := by
  filter_upwards [w.bounded,Lp.coeFn_smul w.d⁻¹ (Shape w.a),Shape_ae w.a] with ξ h hs he
  rw [H₂,hs,Pi.smul_apply,smul_eq_mul,he,abs_mul,abs_of_pos (inv_pos.mpr w.d_pos),
    inv_mul_le_iff₀ w.d_pos,abs_of_nonneg (shape_nonneg _),mul_comm]
  exact (shape_le _).trans h

theorem slope_sup (w : D.Well) :
    BoundedBy (w.d⁻¹ • Slope w.a - w.A) ((size g)^2*w.d) := by
  filter_upwards [Lp.coeFn_sub (w.d⁻¹ • Slope w.a) w.A,Lp.coeFn_smul w.d⁻¹ (Slope w.a),
    Slope_ae w.a,Lp.coeFn_smul w.d⁻¹ w.a,w.bounded] with ξ he h₁ h₂ h₃ hb
  rw [he,Pi.sub_apply,h₁,Pi.smul_apply,h₂,A,h₃,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr w.d_pos),inv_mul_le_iff₀ w.d_pos]
  refine (slope_defect _).trans ?_
  nlinarith only [shape_nonneg (w.a ξ),shape_sq (w.a ξ),sq_nonneg (shape (w.a ξ)),
    pow_le_pow_left₀ (abs_nonneg _) hb 2,sq_abs (w.a ξ)]

theorem state_error (w : D.Well) :
    w.A + D.Y = greenMap D.hg
      (inject D.hg (cut (du_le_dx D.hg) (w.R+D.P)) - w.ε • w.H₂) := by
  rw [map_add,w.feedback_unit,D.P_control,map_add,map_sub,map_add,map_smul,w.a_repr]
  change transfer D.hg w.u - _ + D.Y = transfer D.hg w.u + D.Y - _
  abel

end Well

def WallLimit (X : ℕ → H g) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, WallBound (X n) δ

theorem AxisLimit.state_wall (h : AxisLimit w u) : WallLimit (fun n => (w n).A+D.Y) := by
  intro δ hδ
  have he : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := h.small
  have hb := he.mul_const (size g)
  rw [zero_mul] at hb
  filter_upwards [h.r.eventual (half_pos hδ),hb.eventually_le_const (half_pos hδ)] with n hr hn
  rw [sub_neg_eq_add] at hr
  rw [(w n).state_error]
  refine green_wall D.hg hδ.le ?_
  filter_upwards [hr,(w n).unit_sup_shape,
    Lp.coeFn_sub (inject D.hg (cut (du_le_dx D.hg) ((w n).R + D.P))) ((w n).ε • (w n).H₂),
    actuator_field D.hg ((w n).R+D.P),Lp.coeFn_smul (w n).ε (w n).H₂]
    with ξ hx hy hs ha hc
  rw [hs,Pi.sub_apply,ha,hc,Pi.smul_apply,smul_eq_mul]
  have h₁ : |(actuator g).indicator (⇑((w n).R+D.P)) ξ| ≤ δ/2 := by
    by_cases hi : ξ ∈ actuator g
    · rwa [indicator_of_mem hi]
    rw [indicator_of_notMem hi,abs_zero]; exact (half_pos hδ).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (w n).ep]
  linarith only [hn,h₁,mul_le_mul_of_nonneg_left hy (w n).ep.le]

end Datum
end HeatSelection.Switch
