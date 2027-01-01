module

public import HeatProof.SwitchCut

/-!
# Uniform residence on both sides of the cut for the original input and adjoint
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


theorem part_tube (b : Bool) (hc : 0 < c) {S : ℝ} (hS : 0 ≤ S) :
    ∃ B μ : ℝ, 0 < B ∧ 0 < μ ∧ ∀ᶠ T in atTop,
    ∀ ⦃s t : ℝ⦄ ⦃u : H g⦄ ⦃f : Input g⦄ ⦃y p : Path g⦄ ⦃v : Representative g⦄,
      System w.model T u f y p S → Represents T f p v → 0 ≤ s → t ≤ T →
      h.Frame T (w.optPath y p) → 0 < h.value T (w.optPath y p) →
      h.Separated T (w.optPath y p) b s t c →
      Residence w.task (w.site b) B μ s t y v p := by
  have hf : StrictFrequency w.task (w.site b) := by
    cases b
    · exact h.h.valid.both.2
    exact h.h.valid.both.1
  obtain ⟨η,hη,hn⟩ := (w.at_site b).tube w.model hf hS
  obtain ⟨A,hA,he⟩ := ((eventually_ge_atTop 0).and (h.crossing_tube hc hη)).exists
  have hl : 0 < marginLength P w A := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg P.lpos (P.p.lag_nn w)) hA
  obtain ⟨B,μ,hB,hμ,hb⟩ := hn _ hl
  refine ⟨B,μ,hB,hμ,?_⟩
  filter_upwards [he] with T ht s t u f y p v hj hv hs ht' hi hp hh
  apply hb hj hv hs ht'
  exact ht _ hi hp b _ _ hs ht' hh

theorem both_tubes {S : ℝ} (hS : 0 ≤ S) :
    ∃ B μ : ℝ, 0 < B ∧ 0 < μ ∧ ∀ᶠ T in atTop,
    ∀ ⦃s : ℝ⦄ ⦃u : H g⦄ ⦃f : Input g⦄ ⦃y p : Path g⦄ ⦃v : Representative g⦄,
      System w.model T u f y p S → Represents T f p v → h.Split T (w.optPath y p) s →
      Residence w.task w.a B μ 0 s y v p ∧ Residence w.task 0 B μ s T y v p := by
  obtain ⟨B,μ,hB,hμ,hb⟩ := h.part_tube true (half_pos w.d_pos) hS
  obtain ⟨C,ν,hC,hν,hc⟩ := h.part_tube false (half_pos w.d_pos) hS
  refine ⟨max B C,min μ ν,hB.trans_le (le_max_left _ _),lt_min hμ hν,?_⟩
  filter_upwards [hb,hc] with T hb hc s u f y p v hj hv hi
  exact ⟨(hb hj hv le_rfl hi.bounds.2.le hi.frame hi.positive hi.first).mono
      hB.le (le_max_left _ _) (min_le_left _ _),
    (hc hj hv hi.bounds.1.le le_rfl hi.frame hi.positive hi.second).mono
      hC.le (le_max_right _ _) (min_le_right _ _)⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
