module

public import HeatProof.InitialComparison

/-!
# Simultaneous realization of supports and shifted boundary pairs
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


include h

theorem support_runs :
    ∃ C : ℝ, ∀ u : H g, BoundedBy u K → ∃ F Z, h.Runs F Z ∧
      (∀ n, (Z n 0).1 = u) ∧ ∀ n, SupportsAt (HeatSelection.value w.task (F n)) K u
        (w.terminal-(Z n 0).2) C := by
  obtain ⟨S,C,hS,hc⟩ := w.model.optimal_support P.nn
  refine ⟨C,?_⟩
  intro u hu
  have hh : ∀ᶠ T in atTop, ∃ X, h.Frame T X ∧ (X 0).1 = u ∧
      SupportsAt (HeatSelection.value w.task T) K u (w.terminal-(X 0).2) C := by
    filter_upwards [h.frames,eventually_ge_atTop (0:ℝ)] with T hf ht
    obtain ⟨v,y,ho,_⟩ := w.model.optimal_exists ht u
    obtain ⟨p,hp,he⟩ := hc hu ho
    have hi : w.Best K T (w.optPath y p) := by
      refine ⟨Well.shot_of_system hp hS P.nn hu,v,?_,hp.input.mono fun _ h' => w.input_eq h'⟩
      change Optimal w.task T (y 0) v y
      rwa [ho.1.2.2.2.1]
    refine ⟨_,hf _ hi,ho.1.2.2.2.1,?_⟩
    simpa only [Well.optPath,sub_sub_cancel] using he
  obtain ⟨F,Z,i,hi⟩ := h.runs_of_frequent (Q := fun T X => (X 0).1 = u ∧
    SupportsAt (HeatSelection.value w.task T) K u (w.terminal-(X 0).2) C) hh.frequently
  exact ⟨F,Z,i,fun n => (hi n).1,fun n => (hi n).2⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
