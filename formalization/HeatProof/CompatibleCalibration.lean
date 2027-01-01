module

public import HeatProof.CalibratedAgreement

/-!
# Compatibility of all calibrated prefixes, including their closed endpoints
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


theorem calibration_agrees (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R)
    (hf : Calibrated w.task W T u a f) (hj : Calibrated w.task W U u b j)
    (hs : 0 < s) (ht : s ≤ T) (hu' : s ≤ U) :
    EqOn f j (Icc 0 s) ∧ a =ᵐ[dt 0 s] b := by
  obtain ⟨af,y,hy,_⟩ := hl.optimal_subseq w.model zero_le_one (f s)
  obtain ⟨bj,z,hz,_⟩ := hl.optimal_subseq w.model zero_le_one (j s)
  obtain ⟨he,hc⟩ := h.calibration_interior hl hr hu
    ((hf.restrict w.model hl hs.le ht).join w.model hy)
    ((hj.restrict w.model hl hs.le hu').join w.model hz) hs (lt_add_one _)
  constructor
  · intro r h'
    simpa only [join_left h'] using he h'
  filter_upwards [hc,dt_ae_closed 0 s] with r h' h''
  simpa only [join_left h''] using h'

theorem calibration_point (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R)
    (hf : Calibrated w.task W T u a f) (hj : Calibrated w.task W U u b j)
    (hs : 0 ≤ s) (ht : s ≤ T) (hu' : s ≤ U) : f s = j s := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [hf.state.2.2.2.1,hj.state.2.2.2.1]
  exact (h.calibration_agrees hl hr hu hf hj hs ht hu').1 (right_mem_Icc.mpr hs.le)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
