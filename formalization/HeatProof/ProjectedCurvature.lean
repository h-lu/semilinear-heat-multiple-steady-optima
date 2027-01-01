module

public import HeatProof.ResidualConvergence

/-!
# Projecting onto the corrected zero direction before passing to the limit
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

theorem Well.project {z : D.Well} {i : Bool} (h : D.Root (z.V i) (z.rate i)) :
    z.d^2 * symp (D.branch (z.V i) 0) (z.scaledRhs i) =
      D.scalar (z.V i) 0 * D.read z.pair := by
  have he := h.sym h.zero.branch_graph (z.scaled_graph i)
  simpa only [zero_smul,add_zero,symp_smul,D.read_eq] using he

namespace AxisLimit
variable (h : AxisLimit w u)
include h

theorem pair_limit : Tendsto (fun n => (w n).pair) atTop (𝓝 (-D.axisPair)) :=
  h.a.strong.prodMk_nhds h.r.strong

theorem scalar_limit (i : Bool) :
    Tendsto (fun n => D.scalar ((w n).V i) 0 / (w n).d^2) atTop (𝓝 D.quarticCoeff) := by
  have hf := branch_limit (h.frame_limit i) (tendsto_const_nhds (x := (0:ℝ)))
  have hn := (symp_cont.tendsto _).comp (hf.prodMk_nhds (h.residual_limit i))
  have hd := (D.read.continuous.tendsto _).comp h.pair_limit
  simp only [Function.comp_def,map_neg,D.read_axis] at hd
  simp only [Function.comp_def,D.leading_pair] at hn
  have hh := hn.div hd (by norm_num)
  rw [div_neg_eq_neg_div,div_one,neg_neg] at hh
  apply hh.congr'
  filter_upwards [h.roots i,hd.eventually_ne (by norm_num : (-1:ℝ) ≠ 0)] with n hr he
  rw [Pi.div_apply,div_eq_div_iff he (pow_ne_zero _ (w n).d_pos.ne'),mul_comm _ ((w n).d^2)]
  exact Well.project hr

end AxisLimit
end Datum
end HeatSelection.Switch
