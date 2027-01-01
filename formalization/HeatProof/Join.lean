module

public import HeatProof.TimeShift

/-!
# Concatenation with an unrestricted terminal state

Solve for the joined input, then identify the two restrictions by uniqueness.
In particular, no regularity at the initial time of the second piece is assumed.

-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section

variable {E : Type} {a b : ℝ} {v w : ℝ → E}

def joinAt (a : ℝ) (v w : ℝ → E) (r : ℝ) := if r ≤ a then v r else w (r-a)

theorem join_left : EqOn (joinAt a v w) v (Icc 0 a) :=
  fun _ hr => ite_eq_left hr.2

theorem join_right (h : v a = w 0) (_hb : 0 ≤ b) :
    EqOn (offset a (joinAt a v w)) w (Icc 0 b) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hpos
  · subst r
    simp [joinAt,h]
  · simp [offset,joinAt,not_le.mpr (lt_add_of_pos_right a hpos)]

theorem join_right_ae : offset a (joinAt a v w) =ᵐ[dt 0 b] w := by
  filter_upwards [dt_ae 0 b] with r hr
  simp [offset,joinAt,not_le.mpr (lt_add_of_pos_right a hr.1)]

theorem join_left_ae : joinAt a v w =ᵐ[dt 0 a] v := by
  filter_upwards [dt_ae_closed 0 a] with _ hr using join_left hr

theorem join_mem [NormedAddCommGroup E] (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : MemLp v 2 (dt 0 a)) (hw : MemLp w 2 (dt 0 b)) :
    MemLp (joinAt a v w) 2 (dt 0 (a+b)) := by
  have h₁ : MemLp (joinAt a v w) 2 (dt 0 a) := hv.ae_eq join_left_ae.symm
  have h₂ : MemLp (joinAt a v w) 2 (dt a (a+b)) := by
    have hm := dt_offset a 0 b
    rw [add_zero] at hm
    have hm' : MeasurableEmbedding (fun r : ℝ => a+r) := (MeasurableEquiv.addLeft a).measurableEmbedding
    rw [← hm.map_eq,hm'.memLp_map_measure_iff]
    exact hw.ae_eq join_right_ae.symm
  apply (h₁.add_measure h₂).mono_measure
  unfold dt
  rw [← Icc_union_Icc_eq_Icc ha (le_add_of_nonneg_right hb)]
  exact Measure.restrict_union_le _ _

end

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}

theorem cost_congr (P : Problem g) (he : u =ᵐ[dt 0 T] v) (h : EqOn y z (Icc 0 T)) :
    cost P T u y = cost P T v z := by
  apply integral_congr_ae
  filter_upwards [he,dt_ae_closed 0 T] with r hr ht
  rw [h ht,hr]

theorem Heat.join (hy : Heat P a x u y) (hz : Heat P b (y a) v z) (hp : Model P) :
    Heat P (a+b) x (joinAt a u v) (joinAt a y z) := by
  obtain ⟨Y,hY,_⟩ := hp.heat_exists (add_nonneg hy.1 hz.1) x
    (join_mem hy.1 hz.1 hy.2.1 hz.2.1)
  have he := (hY.restrict hp.geometry hy.1 (le_add_of_nonneg_right hz.1)).unique hy hp join_left_ae
  have hr := hY.after hp.geometry hy.1 hz.1
  rw [he (right_mem_Icc.mpr hy.1)] at hr
  have he' := hr.unique hz hp join_right_ae
  refine hY.congr hp.geometry EventuallyEq.rfl ?_
  intro r h
  rcases le_or_gt r a with hl | hl
  · exact (he ⟨h.1,hl⟩).trans (ite_eq_left hl).symm
  · have hx := he' (show r-a ∈ Icc 0 b from ⟨sub_nonneg.mpr hl.le,by linarith [h.2]⟩)
    simp only [offset,add_sub_cancel] at hx
    simpa [joinAt,hl.not_ge] using hx

theorem Heat.join_cost (hy : Heat P a x u y) (hz : Heat P b (y a) v z) (hp : Model P) :
    cost P (a+b) (joinAt a u v) (joinAt a y z) = cost P a u y + cost P b v z := by
  rw [(hy.join hz hp).cost_split hp hy.1 hz.1,cost_congr P join_left_ae join_left,
    cost_congr P join_right_ae (join_right hz.2.2.2.1.symm hz.1)]

theorem Heat.join_end (_hy : Heat P a x u y) (hz : Heat P b (y a) v z) :
    joinAt a y z (a+b) = z b := join_right hz.2.2.2.1.symm hz.1 (right_mem_Icc.mpr hz.1)

theorem Heat.join_value (hy : Heat P a x u y) (hp : Model P) (hb : 0 ≤ b) :
    value P (a+b) x ≤ cost P a u y + value P b (y a) := by
  obtain ⟨v,z,hz,he⟩ := hp.optimal_exists hb (y a)
  rw [← he,← hy.join_cost hz.1 hp]
  exact (hy.join hz.1 hp).value_le hp

theorem Heat.split_value (hy : Heat P T x u y) (hp : Model P) (ht : t ∈ Icc 0 T) :
    value P T x ≤ cost P t u y + value P (T-t) (y t) := by
  simpa using (hy.restrict hp.geometry ht.1 ht.2).join_value hp (sub_nonneg.mpr ht.2)

theorem Heat.suffix_value (hy : Heat P T x u y) (hp : Model P) (ht : t ∈ Icc 0 T) :
    value P (T-t) (y t) ≤ action P u y t T := by
  rw [← part_cost]
  exact (hy.part hp.geometry ht.1 ht.2 le_rfl).value_le hp

theorem Optimal.split_value (hy : Optimal P T x u y) (hp : Model P) (ht : t ∈ Icc 0 T) :
    value P T x = cost P t u y + value P (T-t) (y t) := by
  refine le_antisymm (hy.1.split_value hp ht) ?_
  rw [← hy.cost_eq,show cost P T u y = cost P t u y + action P u y t T from
    (hy.1.action_add hp le_rfl ht.1 ht.2 le_rfl).symm]
  exact add_le_add_right (hy.1.suffix_value hp ht) _

theorem Optimal.after (hy : Optimal P (a+b) x u y) (hp : Model P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Optimal P b (y a) (offset a u) (offset a y) := by
  apply ((hy.1.after hp.geometry ha hb).optimal_iff hp).mpr
  have he := hy.split_value hp ⟨ha,le_add_of_nonneg_right hb⟩
  rw [← hy.cost_eq,hy.1.cost_split hp ha hb,add_sub_cancel_left] at he
  exact add_left_cancel he

end HeatSelection
