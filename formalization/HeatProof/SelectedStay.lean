module

public import HeatProof.UniformWindow

/-!
# Single exponential residence for every positive horizon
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


theorem stays (hu : BoundedBy u K) (hs : -w.d < h.sigma u) : StaysAtZero w.task u := by
  obtain ⟨S,hS,hb⟩ := w.model.optimal_system P.nn
  obtain ⟨η,hη,hh⟩ := w.zero_triple.tracks w.model h.h.valid.both.2 hS
  obtain ⟨A,hA,hi⟩ := h.uniform_stay hs hη
  obtain ⟨T₀,ht⟩ := eventually_atTop.1 (h.frames.and hi)
  let L := max A T₀
  have hL : 0 < L := hA.trans_le (le_max_left _ _)
  obtain ⟨B,μ,hB,hμ,hj⟩ := hh L hL
  refine ⟨B,μ,hB,hμ,?_⟩
  intro T _ f y ho
  obtain ⟨p,hp⟩ := hb hu ho
  apply hj hp
  intro t htime
  have hr := htime.1.trans htime.2
  have hg : T₀ ≤ T := (le_max_right A T₀).trans (hr.trans (sub_le_self _ hL.le))
  obtain ⟨hf,he⟩ := ht T hg
  obtain ⟨q,_,_,hk,_⟩ := w.optimal_best P.nn hu ho
  have hw := he _ (hf _ hk) ho.1.2.2.2.1
  exact (hw.mono (le_max_left A T₀)) t (by rwa [zero_add])

end Prepared

end Settings

end Datum
end HeatSelection.Switch
