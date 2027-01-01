module

public import HeatProof.Continuity

/-!
# From the backward equation to a continuous representative of the input
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

variable {p q l w : Path g} {hp : Model P} {A N : ℝ}

theorem Derivatives.linear (hd : Derivatives 0 T p q l) (ht : 0 ≤ T) :
    LinearHeat T (p 0) (q-l) p :=
  ⟨ht,hd.1.sub hd.2.1,hd.primitive.continuous ht,rfl,fun _ hs _ =>
    ⟨q,l,hd.restrict hs.le le_rfl,Eventually.of_forall fun _ => by simp⟩⟩

theorem Backward.sup_continuous (hb : Backward hp T y p q l) (ht : 0 ≤ T)
    (hs : ∀ r ∈ Icc 0 T, BoundedBy (y r) S)
    (ha : ∀ r ∈ Icc 0 T, BoundedBy (p r) A) :
    SupContinuous p T := by
  obtain ⟨K,Q,hQ⟩ := hp.coefficient S
  obtain ⟨C,_,hc⟩ := hp.source_bound S
  let M := |C*‖ones g‖+K*(A*‖ones g‖)|
  have hm : ∀ᵐ r ∂dt 0 T, ‖-q r-l r‖ ≤ M := by
    filter_upwards [hb.equation,dt_ae_closed 0 T] with r he hr
    have h : -q r-l r = sourceField hp (y r) - Q.act (y r) (p r) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (-q r) (l r),Lp.coeFn_neg (q r),
        Lp.coeFn_sub (sourceField hp (y r)) (Q.act (y r) (p r)),sourceField_ae hp (y r),
        Q.act_ae (y r) (p r),hs r hr,he] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
      rw [h₁,h₃,Pi.sub_apply,Pi.sub_apply,h₂,Pi.neg_apply,h₄,h₅,hQ _ h₆,← h₇,add_sub_cancel_right]
    rw [h]
    exact ((norm_sub_le _ _).trans (add_le_add (hc _ (hs r hr)).norm_le
      ((Q.act_le _ _).trans (mul_le_mul_of_nonneg_left (ha r hr).norm_le Q.nonneg)))).trans
        (le_abs_self _)
  have h := hb.derivatives.reverse_full.linear ht
  rw [show backwards T p 0 = 0 by simp [backwards,hb.terminal]] at h
  have hh := h.sup_continuous hp.geometry ((backwards_whole T).quasiMeasurePreserving.ae hm)
    (abs_nonneg _)
  intro s hs ε hε
  have hr {r : ℝ} (h : r ∈ Icc 0 T) : T-r ∈ Icc 0 T := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have ht' : ContinuousWithinAt (fun r => T-r) (Icc 0 T) s :=
    (continuous_const.sub continuous_id).continuousWithinAt
  have hi := (ht'.tendsto_nhdsWithin (s := Icc 0 T) (fun _ h => hr h)).eventually
    (hh (T-s) (hr hs) ε hε)
  simpa only [backwards,sub_sub_cancel] using hi

theorem SupContinuous.represent (hc : SupContinuous p T) (hg : Allowed g)
    (ha : ∀ r ∈ Icc 0 T, BoundedBy (p r) A)
    (hu : ∀ᵐ r ∂dt 0 T, u r = -cut (du_le_dx hg) (p r)) :
    ∃ w, Represents T u p w := by
  classical
  have hm (r : ℝ) (h : r ∈ Icc 0 T) : MemLp (fun ξ => -p r ξ) ∞ (du g) := by
    refine memLp_top_of_bound ((Lp.aestronglyMeasurable (p r)).mono_measure
      (du_le_dx hg)).neg A ?_
    filter_upwards [ae_mono (du_le_dx hg) (ha r h)] with ξ hξ
    rw [norm_neg,Real.norm_eq_abs]
    exact hξ
  let w : Representative g := fun r => if h : r ∈ Icc 0 T then (hm r h).toLp _ else 0
  have he (r : ℝ) (hr : r ∈ Icc 0 T) : ∀ᵐ ξ ∂du g, w r ξ = -p r ξ := by
    unfold w
    rw [dite_eq_left hr]
    exact (hm r hr).coeFn_toLp
  refine ⟨w,?_,?_,he⟩
  · intro s hs
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,hc s hs _ (half_pos hε)] with t ht h
    have hb : ∀ᵐ ξ ∂du g, ‖(w t-w s) ξ‖ ≤ ε/2 := by
      filter_upwards [he t ht,he s hs,Lp.coeFn_sub (w t) (w s),
        ae_mono (du_le_dx hg) h,ae_mono (du_le_dx hg) (Lp.coeFn_sub (p t) (p s))]
        with ξ h₁ h₂ h₃ h₄ h₅
      rw [h₃,Pi.sub_apply,h₁,h₂,neg_sub_neg,Real.norm_eq_abs,abs_sub_comm]
      rw [h₅,Pi.sub_apply] at h₄
      exact h₄
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    simpa using Lp.norm_le_of_ae_bound (half_pos hε).le hb
  filter_upwards [hu,dt_ae_closed 0 T] with r hr ht
  rw [hr]
  filter_upwards [he _ ht,Lp.coeFn_neg (cut (du_le_dx hg) (p r)),cut_ae (du_le_dx hg) (p r)]
    with ξ h₁ h₂ h₃
  rw [h₁,h₂,Pi.neg_apply,h₃]

end HeatSelection
