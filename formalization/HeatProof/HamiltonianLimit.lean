module

public import HeatProof.WellFields

/-!
# Operator norm convergence to the same limiting Hamiltonian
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


open Spectral

theorem fixed_N (D : Datum g) : Uniform g (fun _ => D.N) D.N :=
  Uniform.fixed D.weight_bound.choose_spec.1.le D.weight_bound.choose_spec.2

theorem fixed_watch (g : Geometry) : Uniform g (fun _ => Well.watch g) (Well.watch g) := by
  apply Uniform.fixed zero_le_one
  filter_upwards with ξ
  by_cases hi : ξ ∈ exterior g <;> simp [Well.watch,hi]

namespace AxisLimit
variable (h : AxisLimit w u)
include h

theorem eps : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := h.small

theorem unit_op (i : Bool) :
    Tendsto (fun n => ((w n).lin i).Q) atTop (𝓝 (ContinuousLinearMap.id ℝ (H g))) := by
  have he := (Uniform.constants g (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)
    from tendsto_const_nhds)).add ((Uniform.constants g h.eps).mul (h.slope_zero_limit i))
  simp only [zero_mul,add_zero] at he
  exact he.op (fun n => (w n).lin_Q i)
    (fun x => Eventually.of_forall fun ξ => (one_mul (x ξ)).symm)

theorem weight_op (i : Bool) :
    Tendsto (fun n => ((w n).lin i).M) atTop (𝓝 (-(D.threshold • D.mulN))) := by
  have he := (((Uniform.constants g h.small.beta).mul (fixed_watch g)).sub
    (((Uniform.constants g h.small.level).mul D.fixed_N).mul (h.bend i))).add
      (((Uniform.constants g h.eps).mul (h.bend i)).mul (h.price i))
  simp only [mul_one,zero_mul,zero_sub,add_zero] at he
  refine he.op (fun n => (w n).lin_M i) ?_
  intro x
  filter_upwards [Lp.coeFn_neg (D.threshold • D.mulN x),Lp.coeFn_smul D.threshold (D.mulN x),
    D.mulN_ae x] with ξ hn hs hm
  rw [neg_apply,smul_apply,hn,Pi.neg_apply,hs,Pi.smul_apply,smul_eq_mul,hm,neg_mul,mul_assoc]

theorem frame_limit (i : Bool) : Tendsto (fun n => (w n).V i) atTop (𝓝 D.ref) := by
  have hh := ((blocks_cont D.hg).tendsto _).comp
    ((h.unit_op i).prodMk_nhds (h.weight_op i))
  simpa only [Function.comp_def,Well.V,frame,ref] using hh

end AxisLimit
end Datum
end HeatSelection.Switch
