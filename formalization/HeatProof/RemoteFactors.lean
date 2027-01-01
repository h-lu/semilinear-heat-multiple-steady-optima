module

public import HeatProof.SelectedWells

/-!
# Small remote errors on the scale of growth along the entire central segment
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
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}


def flightFactor := 18*‖coords D‖*P.d.coeff P.δ

theorem flightFactor_nn : 0 ≤ P.flightFactor := by
  have hh := zero_le_one.trans (P.d.coeff_large P.dpos)
  unfold flightFactor
  positivity

theorem remote_pos (s : ℝ) : 0 < P.remote s :=
  mul_pos (mul_pos two_pos (tracker_pos _ _ _ P.apos P.tpos)) (Real.exp_pos _)

theorem short_rem (u : ℝ) (hu : u ≤ 20*P.δ) :
    Tendsto (fun t : ℝ => P.remote t * Real.exp (u*t)) atTop (𝓝 0) := by
  have hd : 0 < (P.τ-P.θ)-u := by linarith only [P.fast,P.slow,P.dpos,hu]
  have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)).const_mul
    (2*tracker P.b P.d P.δ P.a P.τ)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [remote,farScale,abs_of_nonneg ht,Function.comp_apply,id,mul_assoc,← Real.exp_add]
  ring_nf

theorem span_rem (w : D.Well) :
    Tendsto (fun T => P.remote (P.span w T)*Real.exp (P.δ*(P.finish w T-P.L))) atTop (𝓝 0) := by
  apply ((P.short_rem (2*P.δ) (by linarith only [P.dpos])).comp (P.span_lim w)).congr
  intro T
  simp only [Function.comp_apply,span]
  ring_nf

end Settings

end Datum
end HeatSelection.Switch
