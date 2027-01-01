module

public import HeatProof.CommonLimit

/-!
# Linearization of a normalized fast entry in the heat state space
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

namespace Prepared
variable {P} (h : P.Prepared w)


def ray (x : Spectral.Phase) := x.2⁻¹ • x

theorem Departure.ray_snd {h : P.Prepared w} (i : h.Departure false x) : (ray x).2 = 1 :=
  inv_mul_cancel₀ i.positive.ne'

theorem Departure.ray_size {h : P.Prepared w} (i : h.Departure false x) :
    ‖ray x‖ ≤ P.startFactor := by
  rw [ray,norm_smul_of_nonneg (inv_pos.mpr i.positive).le,inv_mul_le_iff₀ i.positive,mul_comm]
  have he := i.size
  rwa [show saddle w false = 0 from rfl,sub_zero] at he

def entryMap := (h.h.jet.tangent 0).comp w.chart
def errorFactor := Sheet.Jet.coeff2 P.d P.δ*w.params.K P.a

theorem lift_ray_error (x : Spectral.Phase) :
    ‖h.liftRay x-h.entryMap (ray x)‖ ≤
      errorFactor (P := P) (w := w)*‖w.chart x‖*‖w.chart (ray x)‖ := by
  have he := h.h.jet.error 0 (w.chart x)
  rw [sub_zero] at he
  rw [liftRay,entryMap,ray,map_smul,← smul_sub,norm_smul,map_smul,norm_smul,
    ContinuousLinearMap.comp_apply,restore,restore,map_zero]
  apply (mul_le_mul_of_nonneg_left he (norm_nonneg x.2⁻¹)).trans_eq
  change ‖x.2⁻¹‖ * (errorFactor (P := P) (w := w) * _ * _) = _
  ring

theorem symp_entry (x y : Spectral.Phase) :
    symp (h.entryMap x) (h.entryMap y) = h.h.density 0*(x.1*y.2-x.2*y.1) := by
  rw [entryMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Params.symp_plane,density,map_zero]
  change h.h.fit.toValid.area 0*_ = _
  rw [w.chart_apply,w.chart_apply]
  dsimp
  ring

variable {z : ℕ → Spectral.Phase}

theorem lift_ray_lim (hz : Tendsto z atTop (𝓝 0)) (hx : Tendsto (ray ∘ z) atTop (𝓝 x)) :
    Tendsto (h.liftRay ∘ z) atTop (𝓝 (h.entryMap x)) := by
  have hi := ((w.chart.continuous.continuousAt.tendsto.comp hz).norm.const_mul
    (errorFactor (P := P) (w := w))).mul (w.chart.continuous.continuousAt.tendsto.comp hx).norm
  rw [map_zero,norm_zero,mul_zero,zero_mul] at hi
  have he : Tendsto (fun n => h.liftRay (z n)-h.entryMap (ray (z n))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
        (fun _ => norm_nonneg _) (fun _ => h.lift_ray_error _))
  have ht := he.add (h.entryMap.continuous.continuousAt.tendsto.comp hx)
  simpa only [Function.comp_def,zero_add,sub_add_cancel] using ht

end Prepared

end Settings

end Datum
end HeatSelection.Switch
