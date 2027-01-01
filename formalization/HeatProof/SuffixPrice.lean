module

public import HeatProof.CentralRate

/-!
# The adjoint of the original optimum supports the value of every positive suffix
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {hp : Model P} {T s t r L M S R C A B : ℝ} {x c d : H g}
    {u : Input g} {y p v q l : Path g}


theorem System.tail_system (h : System hp T x u y p S) (hs : s ∈ Icc 0 T) :
    System hp (T-s) (y s) (offset s u) (offset s y) (offset s p) S := by
  obtain ⟨v,l,hb⟩ := h.backward
  have he := dt_mono hs.1 (le_refl T)
  have hm := (dt_offset_zero s T).quasiMeasurePreserving
  have hd : Derivatives (s+0) (s+(T-s)) p v l := by
    rw [add_zero,add_sub_cancel]
    exact hb.derivatives.restrict hs.1 le_rfl
  have hh : Backward hp (T-s) (offset s y) (offset s p) (offset s v) (offset s l) :=
    ⟨by rw [offset_end,hb.terminal],hd.translate,hm.ae (ae_mono he hb.equation)⟩
  exact ⟨h.state.part hp.geometry hs.1 hs.2 le_rfl,hh.adjoint (sub_nonneg.mpr hs.2),
    hm.ae (ae_mono he h.input),
    fun r hr => h.stateBound _ (Icc_subset_Icc_left hs.1 (offset_range hs.2 _ hr)),
    fun r hr => h.adjBound _ (Icc_subset_Icc_left hs.1 (offset_range hs.2 _ hr))⟩

theorem System.same_adj (h : System hp T x u y p S) (j : System hp T x u y q R) (ht : 0 < T) :
    EqOn p q (Icc 0 T) := by
  obtain ⟨_,_,hi⟩ := h.backward
  obtain ⟨_,_,hj⟩ := j.backward
  refine LocalAdjoint.unique hp ⟨_,_,hi.derivatives,hi.equation⟩
    ⟨_,_,hj.derivatives,hj.equation⟩ ht h.stateBound ?_
  filter_upwards [h.input,j.input] with t hu hv
  exact neg_injective (hu.symm.trans hv)

theorem System.tail_support (h : System hp T x u y p S) (ho : Optimal P T x u y)
    (hS : 0 ≤ S) (hs : s ∈ Ioo 0 T) :
    ∃ L, SupportsAt (value P (T-s)) S (y s) (p s) L := by
  obtain ⟨_,L,_,hh⟩ := hp.optimal_support hS
  have ht := Ioo_subset_Icc_self hs
  obtain ⟨q,hq,hl⟩ := hh (h.stateBound _ ht) (ho.tail hp ht.1 ht.2)
  have he := (h.tail_system ht).same_adj hq (sub_pos.mpr hs.2)
    (left_mem_Icc.mpr (sub_nonneg.mpr ht.2))
  rw [offset_zero] at he
  exact ⟨L,he.symm ▸ hl⟩

end HeatSelection
