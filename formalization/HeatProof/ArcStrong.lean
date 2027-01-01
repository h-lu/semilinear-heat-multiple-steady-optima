module

public import HeatProof.ArcHeat

/-!
# Strong equations for both components on interior compact intervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

variable {x : H g} {y z w v l : Path g}


theorem unoffset (a : ℝ) (y : Path g) : offset (-a) (offset a y) = y := by
  ext t
  simp [offset]

namespace Arc

theorem strong_left (h : Arc V S X f) (hg : Allowed g)
    (hi : Icc a t ⊆ S) (ha : a < s) (ht : s < t) :
    ∃ v l, Derivatives s t (firstPart X) v l ∧
      ∀ᵐ r ∂dt s t, v r = l r + (total V X f r).1 := by
  have hl := h.forward hg hi (ha.trans ht).le
  rw [show t-a = -a+t by ring] at hl
  obtain ⟨p,q,hp,he⟩ := hl.strong (-a+s) (by linarith only [ha]) (by linarith only [ht])
  have hh := hp.translate (r := -a) (s := s) (T := t)
  rw [unoffset] at hh
  refine ⟨_,_,hh,?_⟩
  filter_upwards [(dt_offset (-a) s t).quasiMeasurePreserving.ae he] with r hr
  simpa only [offset,add_neg_cancel_left,firstPart] using hr

theorem strong_right (h : Arc V S X f) (hg : Allowed g)
    (hi : Icc s b ⊆ S) (ht : s < t) (hb : t < b) :
    ∃ v l, Derivatives s t (lastPart X) v l ∧
      ∀ᵐ r ∂dt s t, v r = (total V X f r).2 - l r := by
  obtain ⟨p,q,hp,he⟩ := (h.backward hg hi (ht.trans hb).le).strong (b-t)
    (sub_pos.mpr hb) (sub_lt_sub_left ht _)
  have hh := hp.reverse (a := s) (b := t) (T := b)
  rw [backwards_invol] at hh
  refine ⟨_,_,hh,?_⟩
  filter_upwards [(backwards_dt b s t).quasiMeasurePreserving.ae he] with r hr
  simp only [Pi.neg_apply,backwards,lastPart,sub_sub_cancel] at hr ⊢
  rw [hr];abel

theorem derivatives (h : Arc V S X f) (hg : Allowed g)
    (hi : Icc a b ⊆ S) (ha : a < s) (ht : s < t) (hb : t < b) :
    ∃ v l q j, Derivatives s t (firstPart X) v l ∧ Derivatives s t (lastPart X) q j ∧
      ∀ᵐ r ∂dt s t, v r = l r+(total V X f r).1 ∧ q r = (total V X f r).2-j r := by
  obtain ⟨v,l,hv,he⟩ := h.strong_left hg ((Icc_subset_Icc_right hb.le).trans hi) ha ht
  obtain ⟨q,j,hq,hf⟩ := h.strong_right hg ((Icc_subset_Icc_left ha.le).trans hi) ht hb
  exact ⟨v,l,q,j,hv,hq,he.and hf⟩

theorem strong (h : Arc V S X f) (hg : Allowed g)
    (hi : Icc a b ⊆ S) (ha : a < s) (ht : s < t) (hb : t < b) :
    ∃ v, Primitive s t X v ∧ ∀ᵐ r ∂dt s t, Graph V (X r) (v r-f r) := by
  obtain ⟨v,l,q,j,hv,hq,he⟩ := h.derivatives hg hi ha ht hb
  have hi := hv.primitive.1
  have hj := hq.primitive.1
  refine ⟨fun r => (v r,q r),⟨hi.prodMk hj,?_⟩,?_⟩
  · intro r hr
    rw [integral_pair (hi.mono_measure (dt_mono le_rfl hr.2)) (hj.mono_measure (dt_mono le_rfl hr.2))]
    exact Prod.ext (hv.2.2.1 r hr) (hq.2.2.1 r hr)
  filter_upwards [he,hv.2.2.2,hq.2.2.2] with r hr hd hd'
  simp only [Graph,Prod.fst_sub,Prod.snd_sub,hr.1,hr.2,total,Prod.fst_add,Prod.snd_add]
  constructor
  · convert hd using 1 <;> first | rfl | abel
  convert hd' using 1 <;> first | rfl | abel

end Arc

end Spectral
end HeatSelection.Switch
