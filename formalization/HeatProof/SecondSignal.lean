module

public import HeatProof.LoadedLimit

/-!
# The scaled nonlinear signal and its stationary derivative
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


theorem Y_bounded (D : Datum g) : BoundedBy D.Y (size g) := by
  have hs : D.Static 0 D.Y D.first := by
    rw [D.static_eq,zero_smul,sub_zero];rfl
  simpa only [D.first_norm,mul_one] using D.stat_sup (by simp) hs

theorem sq_mem (D : Datum g) : MemLp (fun ξ => (D.Y ξ)^2/2) 2 (dx g) := by
  refine MemLp.of_bound (f := fun ξ => (D.Y ξ)^2/2) ?_ ((size g)^2/2) ?_
  · simp only [sq,div_eq_mul_inv]
    exact ((Lp.aestronglyMeasurable D.Y).mul (Lp.aestronglyMeasurable D.Y)).mul aestronglyMeasurable_const
  filter_upwards [D.Y_bounded] with ξ h
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← sq_abs]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) zero_le_two

def Y₂ (D : Datum g) : H g := D.sq_mem.toLp _

theorem Y₂_ae (D : Datum g) : ∀ᵐ ξ ∂dx g, D.Y₂ ξ = (D.Y ξ)^2/2 := D.sq_mem.coeFn_toLp

theorem Y₂_pos (D : Datum g) : ∀ᵐ ξ ∂dx g, 0 < D.Y₂ ξ := by
  filter_upwards [D.Y_pos,D.Y₂_ae] with ξ hp he
  rw [he]; positivity

namespace Well

def S (w : D.Well) := (w.d^2)⁻¹ • Shape w.a
def J (w : D.Well) := (w.d^2)⁻¹ • core w.a

theorem S_ae (w : D.Well) :
    ∀ᵐ ξ ∂dx g, w.S ξ = (w.A ξ)^2/(root (w.a ξ) + 1) := by
  have ha : ∀ᵐ ξ ∂dx g, w.a ξ = w.d * w.A ξ := by
    have h := Lp.coeFn_smul w.d w.A
    conv at h => lhs; rw [w.unscale_a]
    exact h
  filter_upwards [ha,Lp.coeFn_smul (w.d^2)⁻¹ (Shape w.a),Shape_ae w.a] with ξ he hs hh
  have hp := w.d_pos
  have hr := root_pos (w.a ξ)
  rw [S,hs,Pi.smul_apply,smul_eq_mul,hh,eq_div_iff (by positivity),mul_assoc,shape_mul,he,
    mul_pow,inv_mul_cancel_left₀ (by positivity)]

theorem J_ae (w : D.Well) :
    ∀ᵐ ξ ∂dx g, w.J ξ = w.S ξ / root (w.a ξ) := by
  filter_upwards [Lp.coeFn_smul (w.d^2)⁻¹ (core w.a),core_ae w.a,
    Lp.coeFn_smul (w.d^2)⁻¹ (Shape w.a),Shape_ae w.a] with ξ ha hb hc hd
  rw [J,S,ha,hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hb,hd,mul_div_assoc]

theorem S_norm (w : D.Well) : ‖w.S‖ ≤ (size g)^2 := by
  have hh := w.d_pos
  rw [S,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
  exact D.shape_small w.range.modulus w.state

theorem factor (w : D.Well) :
    w.d * (w.l * ⟪w.J,D.mulN w.S⟫_ℝ) = -(w.ε * ⟪w.J,w.R⟫_ℝ) := by
  have hd := w.d_pos
  rw [S,J,R,map_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  linarith only [w.scale_equation]

end Well
end Datum
end HeatSelection.Switch
