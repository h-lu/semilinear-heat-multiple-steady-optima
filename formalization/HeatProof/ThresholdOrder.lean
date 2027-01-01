module

public import HeatProof.ThresholdLevels

/-!
# The order of both levels and the sign on each side of a threshold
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
open Prepared
namespace Oriented
variable {K₀ A B s t c r : ℝ} {u v : H g} {P : Settings D (enlarged K₀)}
    (o : P.Oriented A w)


theorem location_in (w : D.Well) (i : Bool) : w.location i ∈ Icc (-w.d) 0 := by
  cases i
  · exact right_mem_Icc.mpr (neg_nonpos.mpr w.d_pos.le)
  exact left_mem_Icc.mpr (neg_nonpos.mpr w.d_pos.le)

def mark (hk : 0 < K₀) (i : Bool) (u : H g) : ℝ := by
  classical
  exact if hu : u ∈ centered g K₀ then (o.reaches hk hu (location_in w i)).choose else 0

theorem mark_spec (hk : 0 < K₀) (hu : u ∈ centered g K₀) (i : Bool) :
    o.mark hk i u ∈ band K₀ ∧ o.response u (o.mark hk i u) = w.location i := by
  classical
  unfold mark
  rw [dite_eq_left hu]
  exact (o.reaches hk hu (location_in w i)).choose_spec

theorem mark_eq (hk : 0 < K₀) (hu : u ∈ centered g K₀) (hs : s ∈ band K₀) (i : Bool) :
    s = o.mark hk i u ↔ o.response u s = w.location i := by
  obtain ⟨hm,he⟩ := o.mark_spec hk hu i
  exact ⟨fun h => h.symm ▸ he,fun h => o.once hu (location_in w i) hs hm h he⟩

theorem mark_lt (hk : 0 < K₀) (hu : u ∈ centered g K₀) (hs : s ∈ band K₀) (i : Bool) :
    s < o.mark hk i u ↔ o.response u s < w.location i := by
  have hi := location_in w i
  obtain ⟨hm,he⟩ := o.mark_spec hk hu i
  constructor
  · intro hl
    by_contra! hh
    have hj : Icc (-(width K₀)) s ⊆ band K₀ := Icc_subset_Icc_right hs.2
    obtain ⟨t,ht,hr⟩ := intermediate_value_Icc hs.1 ((o.continuous hu).mono hj)
      (show w.location i ∈ Icc _ _ from ⟨(o.low_end hu hk).le.trans hi.1,hh⟩)
    exact hl.not_ge ((o.once hu hi (hj ht) hm hr he) ▸ ht.2)
  intro hl
  by_contra! hh
  have hj : Icc s (width K₀) ⊆ band K₀ := Icc_subset_Icc_left hs.1
  obtain ⟨t,ht,hr⟩ := intermediate_value_Icc hs.2 ((o.continuous hu).mono hj)
    (show w.location i ∈ Icc _ _ from ⟨hl.le,hi.2.trans (o.high_end hu hk).le⟩)
  have hx := o.once hu hi (hj ht) hm hr he
  exact hl.ne ((o.mark_eq hk hu hs i).mp (le_antisymm (ht.1.trans_eq hx) hh))

theorem mark_le (hk : 0 < K₀) (hu : u ∈ centered g K₀) (hs : s ∈ band K₀) (i : Bool) :
    s ≤ o.mark hk i u ↔ o.response u s ≤ w.location i := by
  rw [le_iff_lt_or_eq,o.mark_lt hk hu hs i,o.mark_eq hk hu hs i,← le_iff_lt_or_eq]

theorem ordered (hk : 0 < K₀) (hu : u ∈ centered g K₀) :
    o.mark hk true u < o.mark hk false u := by
  obtain ⟨hm,he⟩ := o.mark_spec hk hu true
  rw [o.mark_lt hk hu hm false,he]
  exact neg_neg_of_pos w.d_pos

end Oriented

end Settings

end Datum
end HeatSelection.Switch
