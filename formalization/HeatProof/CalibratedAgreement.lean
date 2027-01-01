module

public import HeatProof.SupportedCauchy

/-!
# Agreement on any common interior interval of calibration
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


theorem calibration_interior (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R)
    (hf : Calibrated w.task W T u a f) (hj : Calibrated w.task W T u b j)
    (hs : 0 < s) (ht : s < T) :
    EqOn f j (Icc 0 s) ∧ a =ᵐ[dt 0 s] b := by
  obtain ⟨c,_,hc⟩ := hf.state.max_state
  obtain ⟨d,_,hd⟩ := hj.state.max_state
  let S := max ‖f c‖ ‖j d‖
  have hS : 0 ≤ S := (norm_nonneg _).trans (le_max_left _ _)
  have hx := hu.mono hr.le
  have hy := hc.mono (le_max_left _ ‖j d‖)
  have hz := hd.mono (le_max_right ‖f c‖ _)
  obtain ⟨M,hM,hm⟩ := hl.input_bound w.model hS
  have h₁ := hf.state.bounded w.model hx.norm_le hx P.nn (hm hy hf) hM
  have h₂ := hj.state.bounded w.model hx.norm_le hx P.nn (hm hz hj) hM
  obtain ⟨A,L,_,hh⟩ := hl.adjoint_support w.model P.nn hS
  obtain ⟨p,hp,hA,he,hp'⟩ := hh hx hy hf hs ht
  obtain ⟨q,hq,hB,he',hq'⟩ := hh hx hz hj hs ht
  have h₀ := h.support_unique hl hr hu (hA _ (left_mem_Icc.mpr hs.le))
    (hB _ (left_mem_Icc.mpr hs.le)) he he'
  have hi := Well.local_unique (hf.state.restrict D.hg hs.le ht.le)
    (hj.state.restrict D.hg hs.le ht.le) hp hq hp' hq'
    (fun r hr => h₁ r (Icc_subset_Icc_right ht.le hr))
    (fun r hr => h₂ r (Icc_subset_Icc_right ht.le hr)) hB hs h₀
  refine ⟨fun r hr => (hi r hr).1,?_⟩
  filter_upwards [dt_ae_closed 0 s,hp',hq'] with r hr hy hz
  rw [hy,hz,(hi r hr).2]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
