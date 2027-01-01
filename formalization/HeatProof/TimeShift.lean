module

public import HeatProof.WellPosed

/-!
# Translation of time segments for the Dirichlet equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section

variable {E : Type} {a b s t : ℝ}

def offset (a : ℝ) (w : ℝ → E) (r : ℝ) := w (a + r)

@[simp] theorem offset_zero (a : ℝ) (w : ℝ → E) : offset a w 0 = w a :=
  congrArg w (add_zero _)

@[simp] theorem zero_offset (w : ℝ → E) : offset 0 w = w := by ext; simp [offset]

@[simp] theorem offset_end (a b : ℝ) (w : ℝ → E) : offset a w (b-a) = w b := by simp [offset]

theorem dt_offset (a s t : ℝ) :
    MeasurePreserving (fun r => a+r) (dt s t) (dt (a+s) (a+t)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Icc (a := a+s) (b := a+t))
  rwa [show (fun r => a + r) ⁻¹' Icc (a+s) (a+t) = Icc s t by ext; simp] at h

theorem dt_offset_zero (a b : ℝ) :
    MeasurePreserving (fun r => a+r) (dt 0 (b-a)) (dt a b) := by
  simpa using dt_offset a 0 (b-a)

theorem offset_range (_h : a ≤ b) (r : ℝ) (hr : r ∈ Icc 0 (b-a)) : a+r ∈ Icc a b :=
  ⟨le_add_of_nonneg_right hr.1,by linarith only [hr.2]⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem offset_integral (w : ℝ → E) (a s t : ℝ) :
    (∫ r, w (a+r) ∂dt s t) = ∫ r, w r ∂dt (a+s) (a+t) :=
  (dt_offset a s t).integral_comp (MeasurableEquiv.addLeft a).measurableEmbedding w

theorem part_integral (w : ℝ → E) (a b : ℝ) :
    (∫ r, w (a+r) ∂dt 0 (b-a)) = ∫ r, w r ∂dt a b :=
  (dt_offset_zero a b).integral_comp (MeasurableEquiv.addLeft a).measurableEmbedding w

theorem Primitive.offset {w z : ℝ → E} (h : Primitive (a+s) (a+t) w z) :
    Primitive s t (offset a w) (offset a z) := by
  refine ⟨((dt_offset a s t).integrable_comp h.1.aestronglyMeasurable).mpr h.1,fun r hr => ?_⟩
  unfold HeatSelection.offset
  rw [offset_integral]
  exact h.2 _ ⟨add_le_add_right hr.1 _,add_le_add_right hr.2 _⟩

end

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}

theorem Balance.translate {W : Path g} (h : Balance P (a+s) (a+t) y W) :
    Balance P s t (offset a y) (offset a W) := by
  obtain ⟨v,w,F,hv,hF,hb⟩ := h
  have hm := dt_offset a s t
  exact ⟨offset a v,offset a w,offset a F,
    ⟨hv.1.comp_measurePreserving hm,hv.2.1.comp_measurePreserving hm,hv.primitive.offset.2,
      hm.quasiMeasurePreserving.ae hv.2.2.2⟩,
    hF.comp_measurePreserving hm,hm.quasiMeasurePreserving.ae hb⟩

theorem Heat.part (hy : Heat P T x u y) (hg : Allowed g)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Heat P (b-a) (y a) (offset a u) (offset a y) := by
  refine (heat_iff_balance hg).mpr ⟨sub_nonneg.mpr hab,
    (hy.2.1.mono_measure (dt_mono ha hb)).comp_measurePreserving (dt_offset_zero a b),
    hy.2.2.1.comp (continuousOn_const.add continuousOn_id) ?_,offset_zero _ _,
    fun r hr hrb => ?_⟩
  · exact fun q hq => Icc_subset_Icc ha hb (offset_range hab q hq)
  · exact Balance.translate (a := a) (hy.balance hg (add_pos_of_nonneg_of_pos ha hr)
      (add_lt_add_right hrb _) (by simpa using hb))

theorem Heat.after (hy : Heat P (a+b) x u y) (hg : Allowed g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Heat P b (y a) (offset a u) (offset a y) := by
  simpa using hy.part hg ha (le_add_of_nonneg_right hb) le_rfl

def action (P : Problem g) (u : Input g) (y : Path g) (a b : ℝ) : ℝ :=
  ∫ r, running P (y r) (u r) ∂dt a b

theorem part_cost (P : Problem g) (u : Input g) (y : Path g) (a b : ℝ) :
    cost P (b-a) (offset a u) (offset a y) = action P u y a b :=
  part_integral (fun t => running P (y t) (u t)) a b

theorem after_cost (P : Problem g) (u : Input g) (y : Path g) (a b : ℝ) :
    cost P b (offset a u) (offset a y) = action P u y a (a+b) := by
  simpa using part_cost P u y a (a+b)

theorem Heat.action_add (hy : Heat P T x u y) (hp : Model P) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbt : b ≤ t) (ht : t ≤ T) :
    action P u y a b + action P u y b t = action P u y a t :=
  dt_integral_add hab hbt ((hy.running_integrable hp).mono_measure (dt_mono ha ht))

theorem Heat.cost_split (hy : Heat P (a+b) x u y) (hp : Model P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cost P (a+b) u y = cost P a u y + cost P b (offset a u) (offset a y) := by
  rw [after_cost]
  exact (hy.action_add hp le_rfl ha (le_add_of_nonneg_right hb) le_rfl).symm

end HeatSelection
