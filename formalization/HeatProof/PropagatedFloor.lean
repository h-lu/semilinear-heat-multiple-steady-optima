module

public import HeatProof.ComparisonData

/-!
# A strict improvement from the initial boundary, uniform over each finite interval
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
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}

variable {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}

namespace Cooperative
variable (h : D.Cooperative (Icc a b) Y R f j)
include h


theorem back (hb : 0 ≤ R b) (hc : 0 ≤ c)
    (hj : ∀ r ∈ Icc a b, -c • (D.threshold • D.mulN D.Y) ≤ j r) :
    ∀ r ∈ Icc a b, -c • D.P ≤ R r := by
  intro r hr
  have ht : -c • D.P ≤ R b := by
    rw [neg_smul]
    exact (neg_nonpos.mpr (scale_nonneg hc D.price_pos)).trans hb
  exact reverse_order D.hg (rest_reverse D.P_graph (-c)) h.price
    (Icc_subset_Icc_left hr.1) hr.2 ht (fun t ht => hj t (Icc_subset_Icc_left hr.1 ht))

theorem front (hc : 0 ≤ c) (ha : 0 ≤ Y a) (hr : ∀ r ∈ Icc a b, -c • D.P ≤ R r) :
    ∀ r ∈ Icc a b, -c • D.Y ≤ Y r := by
  intro r hi
  have ht : -c • D.Y ≤ Y a := by
    rw [neg_smul]
    exact (neg_nonpos.mpr (scale_nonneg hc D.state_pos)).trans ha
  refine forward_order D.hg (rest_forward D.Y_inside (-c)) h.state
    (Icc_subset_Icc_right hi.2) hi.1 ht ?_
  intro s hs
  have hh := Icc_subset_Icc_right hi.2 hs
  exact (map_smul _ _ _).symm.le.trans ((D.inside_mono (hr _ hh)).trans (h.control _ hh))

theorem seeds (ha : 0 ≤ Y a) (hb : 0 ≤ R b) (hc : 0 ≤ c)
    (hj : ∀ r ∈ Icc a b, -c • (D.threshold • D.mulN D.Y) ≤ j r) :
    ∀ r ∈ Icc a b, -c • D.Y ≤ Y r :=
  h.front hc ha (h.back hb hc hj)

theorem improve (ha : 0 ≤ Y a) (hc : 0 < c)
    (hr : ∀ r ∈ Icc a b, -c • D.P ≤ R r) :
    ∃ d, 0 ≤ d ∧ d < c ∧ ∀ r ∈ Icc a b, -d • D.Y ≤ Y r := by
  obtain ⟨p⟩ := exists_mode D.hg
  obtain ⟨m,hm,hM⟩ := (AboveWall.smul D.lower_Y hc).covers (mode_wall D.hg p)
  obtain ⟨l,hl,hL⟩ := (mode_floor p).covers D.state_wall
  let z := Real.exp (-p.rate*(b-a))*m*l
  have hz : 0 < z := by unfold z; positivity
  refine ⟨c-min c z,sub_nonneg.mpr (min_le_left _ _),sub_lt_self _ (lt_min hc hz),?_⟩
  intro t ht
  have hs := h.state.sub (rest_forward D.Y_inside (-c))
  have he := hs (Icc_subset_Icc_right ht.2) ht.1
  have h₀ : m • p.φ ≤ Y a- -c • D.Y := by
    rw [neg_smul,sub_neg_eq_add]
    exact hM.trans (le_add_of_nonneg_left ha)
  have hh := (p.response (sub_nonneg.mpr ht.1) m).monotone D.hg he h₀ (by
    intro r hh
    have hi := Icc_subset_Icc_right ht.2 (offset_range ht.1 r hh)
    apply sub_nonneg.mpr
    exact (map_smul _ _ _).symm.le.trans ((D.inside_mono (hr _ hi)).trans (h.control _ hi)))
  simp only [offset,add_sub_cancel,Pi.sub_apply] at hh
  rw [neg_smul,sub_neg_eq_add,← sub_le_iff_le_add] at hh
  have ht' : Real.exp (-p.rate*(b-a)) ≤ Real.exp (-p.rate*(t-a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2 _)
      (neg_nonpos.mpr p.pos.le))
  have hl' : min c z ≤ Real.exp (-p.rate*(t-a))*m*l :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht' hm.le) hl.le)
  have hw := (scale_mono D.state_pos hl').trans (by
    rw [mul_smul,mul_smul]
    exact ordered_smul (Real.exp_pos _).le (ordered_smul hm.le hL) :
      (Real.exp (-p.rate*(t-a))*m*l) • D.Y ≤ Real.exp (-p.rate*(t-a)) • m • p.φ)
  rw [neg_sub,sub_smul]
  exact (sub_le_sub_right hw _).trans hh

end Cooperative

end Datum
end HeatSelection.Switch
