module

public import HeatProof.ShotForces

/-!
Absorbing the two coupled small terms without any dependence on duration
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
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}

open Bounds
variable {K M A B : ℝ} {X : ℝ → E g}
namespace Shot
variable {w} (h : w.Shot K T X)
include h


theorem improve (hw : w.Slim) (hM : 0 ≤ M) (hm : ∀ t ∈ Icc 0 T, PairBound (X t) M) :
    ∀ t ∈ Icc 0 T, PairBound (X t) (K+ceilingN D/w.ε+3*w.ε*M) := by
  have hp := ceilingN_pos D
  have hj := h.nn
  have he := w.ep
  have hc : ceilingN D ≤ ceilingN D/w.ε := le_div_self hp.le he w.range.small
  let A := ceilingN D/w.ε+2*w.ε*M
  have ha : 0 ≤ A := by unfold A;positivity
  have hr (r : ℝ) (ht : r ∈ Icc 0 T) : BoundedBy (X r).2 A := by
    have hh := (h.backward ht).bound D.hg ha
      (w.terminal_bound.mono (le_add_of_nonneg_right (by positivity))) (by
        intro q hq
        have hq' : T-q ∈ Icc 0 T :=
          ⟨by linarith only [hq.2,ht.1],sub_le_self _ hq.1⟩
        exact (w.load_bound hw (hm _ hq')).mono (add_le_add_left hc _))
    simpa only [backwards,lastPart,sub_sub_cancel] using hh
  intro t ht
  have h₁ : A + w.ε*M ≤ K+ceilingN D/w.ε+3*w.ε*M := by unfold A;linarith only [hj]
  refine ⟨(h.forward ht).bound D.hg (by positivity)
    (h.state.mono (by linarith only [h₁,ha,mul_nonneg he.le hM,show 0 ≤ ceilingN D/w.ε by positivity]))
    ?_,(hr _ ht).mono ((le_add_of_nonneg_right (by positivity)).trans h₁)⟩
  intro r hq
  have hh := Icc_subset_Icc_right ht.2 hq
  exact (w.drive_bound (hm _ hh).1 (hr _ hh) ha).mono h₁

theorem sup (hw : w.Slim) :
    ∀ t ∈ Icc 0 T, PairBound (X t) (3*(K+ceilingN D/w.ε)) := by
  let A := K+ceilingN D/w.ε
  have hj := h.nn
  have hp := ceilingN_pos D
  have he := w.ep
  have ha : 0 < A := by unfold A;positivity
  let S := {r : ℝ | 0 ≤ r ∧ ∀ t ∈ Icc 0 T, PairBound (X t) r}
  have hs : S.Nonempty := h.bounded
  have hl : BddBelow S := ⟨0,fun _ hh => hh.1⟩
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf S) ha)
  have hb := h.improve hw hr.1 hr.2
  have h₁ : sInf S ≤ A+3*w.ε*r :=
    csInf_le hl (show A+3*w.ε*r ∈ S from ⟨add_nonneg ha.le
      (mul_nonneg (by positivity) hr.1),hb⟩)
  have h₂ : A+3*w.ε*r ≤ 3*A := by
    linarith only [h₁,hr',mul_le_mul_of_nonneg_right hw.size hr.1,ha]
  exact fun t ht => (hb t ht).mono h₂

end Shot

end Datum.Well
end HeatSelection.Switch
