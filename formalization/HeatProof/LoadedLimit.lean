module

public import HeatProof.VanishingLevel

/-!
# Normalized adjoints converge in the full Dirichlet graph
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

def loadUnit (w : D.Well) := w.d⁻¹ • w.load

def freeLoad (w : D.Well) :=
  w.l • D.mulN (w.d⁻¹ • Slope w.a) - w.β • outside g w.A

theorem unit_equation (w : D.Well) :
    w.loadUnit = w.freeLoad - w.ε • multSlope w.a w.R := by
  simp only [loadUnit,load,freeLoad,A,R,map_smul,smul_sub]
  rw [smul_comm w.d⁻¹ w.l,smul_comm w.d⁻¹ w.β,smul_comm w.d⁻¹ w.ε]

theorem R_eq (w : D.Well) : w.R = greenMap D.hg w.loadUnit := by
  rw [R,w.recovers,loadUnit,map_smul]

theorem slope_error (w : D.Well) :
    ‖w.d⁻¹ • Slope w.a - w.A‖ ≤ (size g)^2 * w.d := by
  rw [A,← smul_sub,norm_smul_of_nonneg (inv_nonneg.mpr w.d_pos.le),inv_mul_le_iff₀ w.d_pos]
  refine (defect_norm _).trans ((D.shape_small w.range.modulus w.state).trans ?_)
  unfold d
  exact le_of_eq (by ring)

theorem load_error (w : D.Well) (he : w.ε ≤ 1/2) :
    ‖w.loadUnit - w.freeLoad‖ ≤ w.ε * (2 * ‖w.freeLoad‖) := by
  have h₁ : ‖w.loadUnit - w.freeLoad‖ ≤ w.ε * ‖w.loadUnit‖ := by
    conv_lhs => rw [w.unit_equation,sub_right_comm,sub_self,zero_sub,norm_neg,
      norm_smul_of_nonneg w.ep.le]
    refine mul_le_mul_of_nonneg_left ((multSlope_norm _ _).trans ?_) w.ep.le
    rw [w.R_eq]; exact green_norm _ _
  exact h₁.trans (mul_le_mul_of_nonneg_left (by
    linarith only [h₁,mul_le_mul_of_nonneg_right he (norm_nonneg w.loadUnit),
      norm_le_norm_sub_add w.loadUnit w.freeLoad]) w.ep.le)

end Well

theorem AxisLimit.slope (h : AxisLimit w u) :
    Tendsto (fun n => (w n).d⁻¹ • Slope (w n).a) atTop (𝓝 (transfer D.hg u)) := by
  have hh := squeeze_zero_norm (fun n => (w n).slope_error)
    (by simpa only [mul_zero] using h.scale.const_mul ((size g)^2))
  simpa only [sub_add_cancel,zero_add] using hh.add h.state

theorem AxisLimit.load (h : AxisLimit w u) :
    Tendsto (fun n => (w n).loadUnit) atTop
      (𝓝 (D.threshold • D.mulN (transfer D.hg u))) := by
  have hf : Tendsto (fun n => (w n).freeLoad) atTop
      (𝓝 (D.threshold • D.mulN (transfer D.hg u))) := by
    simpa only [zero_smul,sub_zero,Function.comp_apply,Well.freeLoad] using
      (h.small.level.smul ((D.mulN.continuous.tendsto _).comp h.slope)).sub
        (h.small.beta.smul (((outside g).continuous.tendsto _).comp h.state))
  have he : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := h.small
  have hi := he.mul (hf.norm.const_mul 2)
  rw [zero_mul] at hi
  have hz := squeeze_zero_norm' (f := fun n => (w n).loadUnit - (w n).freeLoad)
    ((he.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).mono fun n hn =>
      (w n).load_error hn) hi
  simpa only [sub_add_cancel,zero_add] using hz.add hf

theorem AxisLimit.costate (h : AxisLimit w u) :
    Tendsto (fun n => (w n).R) atTop (𝓝 (D.back (transfer D.hg u))) :=
  (((greenMap D.hg).continuous.tendsto _).comp h.load).congr fun n => (w n).R_eq.symm

end Datum
end HeatSelection.Switch
