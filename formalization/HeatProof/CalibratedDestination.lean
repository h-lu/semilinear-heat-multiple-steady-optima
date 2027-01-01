module

public import HeatProof.RayTracking

/-!
# The steady limit of every infinite calibrated heat trajectory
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

variable {W : H g → ℝ} {R : ℝ} {a b : Input g} {f j p q : Path g}
include h


theorem calibrated_limit (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R)
    (hf : ∀ T : ℝ, 0 ≤ T → Calibrated w.task W T u a f) :
    Tendsto f atTop (𝓝 (w.point (h.destination u)).1) := by
  have ht : Tendsto (fun t : ℝ => t-P.L) atTop atTop :=
    tendsto_atTop_add_const_right _ (-P.L) tendsto_id
  have hi := (h.shadow_in (hu.mono hr.le)).fst_nhds.comp ht
  have he : Tendsto (fun t => f t-(h.h.shadow (h.trace u) (t-P.L)).1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      ((error_lim P tendsto_abs_atTop_atTop).comp ht)
    filter_upwards [eventually_ge_atTop P.L] with T hT
    have he := h.ray_tracking hl hr hu (hf T (P.lpos.le.trans hT))
      (sub_nonneg.mpr hT) (by rw [add_sub_cancel])
    rw [add_sub_cancel] at he
    exact he
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using he.add hi

end Prepared

end Settings

end Datum
end HeatSelection.Switch
