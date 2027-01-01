module

public import HeatProof.PriceClassification

/-!
# Attainment by one infinite PDE trajectory exactly above the closed lower graph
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


theorem attaining_calibrated (hl : ValueLimit w.task W) (hu : BoundedBy u K)
    (he : HeatSelection.d w.task u 0 = (r : EReal))
    (hy : ∀ t, 0 ≤ t → Heat w.task t u a f) (hf : Tendsto f atTop (𝓝 0))
    (hc : Tendsto (fun t => cost w.task t a f - HeatSelection.m w.task * t) atTop (𝓝 r)) :
    ∀ t, 0 ≤ t → Calibrated w.task W t u a f := by
  have ha := h.zero_price hl hu
  rw [he,← EReal.coe_add,EReal.coe_eq_coe_iff] at ha
  have hb : rho w.task = HeatSelection.m w.task := h.h.valid.mean
  rw [← hb] at hc
  have hh := (hc.add (((hl.continuous w.model).tendsto _).comp hf)).sub_const (W u)
  rw [← ha,sub_self] at hh
  intro t ht
  apply (Calibrated.iff_defect (hy t ht)).mpr
  refine le_antisymm (ge_of_tendsto hh ?_) ((hy t ht).defect_nonneg w.model hl le_rfl ht le_rfl)
  filter_upwards [eventually_ge_atTop t] with T hT
  have hd := (hy T (ht.trans hT)).defect_le w.model hl le_rfl ht hT le_rfl
  rw [defect_full _ _ _ _ T,(hy T (ht.trans hT)).2.2.2.1] at hd
  exact hd

theorem attainment (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R) :
    Attains w.task u ↔ -w.d < h.sigma u := by
  rw [← h.destination_false]
  constructor
  · rintro ⟨a,f,r,he,hy,hf,hc⟩
    have ht := h.calibrated_limit hl hr hu
      (h.attaining_calibrated hl (hu.mono hr.le) he hy hf hc)
    have hh := tendsto_nhds_unique ht hf
    cases hd : h.destination u
    · rfl
    rw [hd] at hh
    exact False.elim (w.a_ne hh)
  intro hd
  obtain ⟨a,f,hf⟩ := h.calibrated_ray hl hr hu
  have ht := h.calibrated_limit hl hr hu hf
  rw [hd] at ht
  obtain ⟨he,hc⟩ := hl.ray_price w.model h.critical_zero hf ht
  refine ⟨a,f,_,he,fun _ h' => (hf _ h').state,ht,?_⟩
  rw [← show rho w.task = HeatSelection.m w.task from h.h.valid.mean]
  exact hc

end Prepared

end Settings

end Datum
end HeatSelection.Switch
