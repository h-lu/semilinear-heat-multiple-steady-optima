module

public import HeatProof.CompatibleCalibration

/-!
# A single admissible infinite trajectory attaining calibration on every prefix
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


theorem calibrated_ray (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R) :
    ∃ (v : Input g) (y : Path g), ∀ T : ℝ, 0 ≤ T → Calibrated w.task W T u v y := by
  let L (n : ℕ) := (n:ℝ)+1
  have hL (n) : 0 < L n := by unfold L;positivity
  choose V Y hy _ using fun n => hl.optimal_subseq w.model (hL n).le u
  let k (r : ℝ) := ⌈r⌉₊
  have hk (r : ℝ) : r ≤ L (k r) := (Nat.le_ceil r).trans (le_add_of_nonneg_right zero_le_one)
  let v : Input g := fun r => V (k r) r
  let y : Path g := fun r => Y (k r) r
  refine ⟨v,y,?_⟩
  intro T ht
  have hf := (hy (k T)).restrict w.model hl ht (hk T)
  have he : EqOn (Y (k T)) y (Icc 0 T) := fun r h' =>
    h.calibration_point (j := Y (k r)) hl hr hu hf (hy (k r)) h'.1 h'.2 (hk r)
  have hc (n : ℕ) : ∀ᵐ r ∂volume, r ∈ Icc 0 (min (L (k T)) (L n)) → V (k T) r = V n r :=
    (ae_restrict_iff' measurableSet_Icc).mp (h.calibration_agrees hl hr hu (hy (k T)) (hy n)
      (lt_min (hL _) (hL _)) (min_le_left _ _) (min_le_right _ _)).2
  have hv : V (k T) =ᵐ[dt 0 T] v := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [ae_all_iff.mpr hc] with r hh hr
    exact hh (k r) ⟨hr.1,le_min (hr.2.trans (hk _)) (hk _)⟩
  refine ⟨hf.state.congr D.hg hv he,?_⟩
  rw [excess,← cost_congr w.task hv he,← he (right_mem_Icc.mpr ht)]
  exact hf.equality

end Prepared

end Settings

end Datum
end HeatSelection.Switch
