module

public import HeatProof.PropagatedFloor

/-!
# Two-ended comparison at the critical tracking weight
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


theorem nonneg (ha : 0 ≤ Y a) (hb : 0 ≤ R b)
    (h₀ : ∃ c : ℝ, 0 ≤ c ∧ ∀ r ∈ Icc a b, -c • D.Y ≤ Y r) :
    (∀ r ∈ Icc a b, 0 ≤ Y r) ∧ (∀ r ∈ Icc a b, 0 ≤ R r) := by
  let A := {c : ℝ | 0 ≤ c ∧ ∀ r ∈ Icc a b, -c • D.Y ≤ Y r}
  have hc : IsClosed A := by
    simp only [A,ofPred_and,ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun r =>
      isClosed_iInter fun _ => isClosed_le
        (continuous_id.neg.smul continuous_const) continuous_const)
  have hd : BddBelow A := ⟨0,fun _ ha => ha.1⟩
  have hm : sInf A ∈ A := hc.csInf_mem h₀ hd
  have hr := h.back hb hm.1 (fun r hi => (h.feedback r hi).floor hm.1 (hm.2 r hi))
  rcases hm.1.eq_or_lt with he|hp
  · have ht := hm.2
    rw [← he,neg_zero,zero_smul] at ht hr
    exact ⟨ht,hr⟩
  obtain ⟨d,hd',hl,hh⟩ := h.improve ha hp hr
  exact ((csInf_le hd (show d ∈ A from ⟨hd',hh⟩)).not_gt hl).elim

theorem from_source (ha : 0 ≤ Y a) (hb : 0 ≤ R b) (hc : 0 ≤ c)
    (hj : ∀ r ∈ Icc a b, -c • (D.threshold • D.mulN D.Y) ≤ j r) :
    (∀ r ∈ Icc a b, 0 ≤ Y r) ∧ (∀ r ∈ Icc a b, 0 ≤ R r) :=
  h.nonneg ha hb ⟨_,hc,h.seeds ha hb hc hj⟩

end Cooperative

theorem ForwardAdd (h : Forward S Y f) (e : Forward S u v) :
    Forward S (Y+u) (f+v) := fun _ _ hi ht => (h hi ht).add (e hi ht)

theorem ReverseAdd (h : Reverse S Y f) (e : Reverse S u v) :
    Reverse S (Y+u) (f+v) := fun _ _ hi ht => (h hi ht).add (e hi ht)

namespace Cooperative

theorem mono (h : D.Cooperative S Y R f j) (hi : I ⊆ S) :
    D.Cooperative I Y R f j :=
  ⟨fun _ _ hu ht => h.state (hu.trans hi) ht,fun _ _ hu ht => h.price (hu.trans hi) ht,
    fun r hr => h.control r (hi hr),fun r hr => h.feedback r (hi hr)⟩

theorem raise {w l : Path g} (h : D.Cooperative S Y R f j)
    (h₁ : Forward S u w) (h₂ : Reverse S v l) (hu : ∀ r ∈ S, 0 ≤ u r)
    (hw : ∀ r ∈ S, inside D.hg (v r) ≤ w r)
    (hl : ∀ r ∈ S, D.threshold • D.mulN (u r) ≤ l r) :
    D.Cooperative S (Y+u) (R+v) (f+w) (j+l) := by
  refine ⟨ForwardAdd h.state h₁,ReverseAdd h.price h₂,fun r hr => ?_,
    fun r hr => (h.feedback r hr).add (hu r hr) (hl r hr)⟩
  rw [Pi.add_apply,map_add,Pi.add_apply]
  exact add_le_add (h.control r hr) (hw r hr)

theorem offset_axis (h : D.Cooperative S Y R f j) (hc : 0 ≤ c) :
    D.Cooperative S (Y+fun _ => c • D.Y) (R+fun _ => c • D.P)
      (f+fun _ => c • inside D.hg D.P) (j+fun _ => c • (D.threshold • D.mulN D.Y)) := by
  refine h.raise (rest_forward D.Y_inside c) (rest_reverse D.P_graph c)
    (fun _ _ => scale_nonneg hc D.state_pos) (fun _ _ => (map_smul _ _ _).le) ?_
  intro _ _
  rw [map_smul,smul_comm D.threshold]

end Cooperative

end Datum
end HeatSelection.Switch
