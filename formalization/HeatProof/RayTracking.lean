module

public import HeatProof.ShadowLimits

/-!
# Tracking a calibrated ray by the selected entry on the heat graph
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


theorem ray_tracking (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R)
    (hf : Calibrated w.task W T u a f) (hs : 0 ≤ s) (ht : P.L+s ≤ T) :
    ‖f (P.L+s)-(h.h.shadow (h.trace u) s).1‖ ≤ error P s := by
  have hh := hu.mono hr.le
  obtain ⟨b,j,hj,F,V,Y,hF,hV,hY⟩ := hl.optimal_subseq w.model hf.state.1 u
  choose Q _ _ hi _ using fun n => w.optimal_best P.nn hh (hV n).2
  let Z n := w.optPath (Y n) (Q n)
  have hz : ∀ᶠ n in atTop, h.Frame (F n) (Z n) :=
    (hF.eventually h.frames).mono fun n hn => hn _ (hi n)
  have hx : Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 (h.trace u)) := by
    intro A ha
    rw [mem_map]
    filter_upwards [hz,hF.eventually (h.around hh ha univ_mem)] with n hn hm
    exact (hm _ hn (hV n).2.1.2.2.2.1).1
  have hb := add_nonneg P.lpos.le hs
  rw [h.calibration_point hl hr hu hf hj hb ht ht]
  apply le_of_tendsto ((hY.tendsto_at (show P.L+s ∈ Icc 0 T from ⟨hb,ht⟩)).sub
    (((h.h.shadow_data s).tendsto _).comp hx).fst_nhds).norm
  filter_upwards [hz,hF.eventually (P.long w (2*s))] with n hn hm
  exact (norm_fst_le _).trans
    ((hn.strip.left hs (by linarith only [hm])).close s right_mem_uIcc)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
