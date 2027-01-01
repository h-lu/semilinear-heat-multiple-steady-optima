module

public import HeatProof.FittedGraph

/-!
# The exact slowly growing eigenmodes are tangent to the invariant graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}


def mode (s : ℝ) (x : E g) (t : ℝ) := Real.exp (s*t) • x

@[simp] theorem mode_zero (s : ℝ) (x : E g) : mode s x 0 = x := by simp [mode]

theorem mode_arc {x : E g} (he : Graph V x (s • x)) :
    Arc V univ (mode s x) 0 := by
  refine ⟨(show Continuous (mode s x) by unfold mode; fun_prop).continuousOn,
    continuousOn_const,?_⟩
  intro a b _ _
  have hc : Continuous (fun r => Real.exp (s*r)) := by fun_prop
  have hh : (∫ r in a..b, Real.exp (s*r))*s = Real.exp (s*b)-Real.exp (s*a) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.exp (s*t)) _
      ((hc.mul continuous_const).intervalIntegrable _ _)
    intro r _
    simpa only [Pi.mul_apply,mul_one] using ((hasDerivAt_id' r).const_mul s).exp
  have hg := he.smul (∫ r in a..b, Real.exp (s*r))
  rw [smul_smul,hh,sub_smul] at hg
  simpa only [mode,Pi.zero_apply,intervalIntegral.integral_zero,sub_zero,
    intervalIntegral.integral_smul_const] using hg

theorem mode_growth {δ : ℝ} (h : |s| ≤ δ) (x : E g) : Growth δ (mode s x) := by
  refine ⟨‖x‖,norm_nonneg _,?_⟩
  intro t
  rw [mode,norm_smul,mul_comm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg t)))

namespace Sheet.Jet
variable {d : Decay D} {δ L A : ℝ} {P : Sheet d δ L} (j : Jet P A)
    {x z : E g}

theorem tangent_mode (hx : Graph D.ref x (-P.field x)) (hs : |s| ≤ δ)
    (he : Graph (D.ref+j.J x) z (s • z)) :
    j.tangent (coords D x) (coords D z) = z := by
  have hh : P.path (coords D x) = fun _ => x :=
    P.unique (P.entire _) ⟨Arc.stationary hx,Growth.constant P.pos.le x⟩ (P.project _)
  have hv : j.Jacobi (coords D x) (coords D z) (mode s z) := by
    refine ⟨?_,mode_growth hs z,by rw [mode_zero]⟩
    apply ((mode_arc he).move D.ref).congr (fun _ _ => rfl)
    intro t _
    simp only [source,hh,add_sub_cancel_left,Pi.zero_apply,add_zero]
  rw [tangent_eq,j.determined (j.linearized _ _) hv,mode_zero]

theorem eigen (hx : Graph D.ref x (-P.field x)) (hs : |s| ≤ δ)
    (he : Graph (D.ref+j.J x) z (s • z)) :
    j.linear (coords D x) (coords D z) = s • coords D z := by
  have hh := D.split_graph (graph_add.mp he)
  rw [map_sub,map_smul,map_sub,map_smul] at hh
  rw [linear,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    P.stationary hx,j.tangent_mode hx hs he]
  apply Prod.ext
  · change D.velCoord z+D.posCoord (j.J x z) = s*D.posCoord z
    exact (eq_sub_iff_add_eq.mp hh.1.symm)
  change 0+D.velCoord (j.J x z) = s*D.velCoord z
  exact eq_sub_iff_add_eq.mp hh.2.symm

end Sheet.Jet

end Spectral
end HeatSelection.Switch
