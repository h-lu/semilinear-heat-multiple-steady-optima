module

public import HeatProof.ArcComponents

/-!
# Forward and backward heat responses on every subinterval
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


namespace Arc

theorem forward (h : Arc V S X f) (hg : Allowed g) (hs : Icc s t ⊆ S) (ht : s ≤ t) :
    LinearHeat (t-s) (X s).1 (offset s (firstPart (total V X f))) (offset s (firstPart X)) := by
  have hi : Icc 0 (t-s) ⊆ (fun r => s+r) ⁻¹' S := by
    intro r hr
    exact hs ⟨le_add_of_nonneg_right hr.1,by linarith only [hr.2]⟩
  have he := ((arc_zero.mp (((arc_total.mp h).1.shift s).mono hi)).1.solve hg
    (sub_nonneg.mpr ht))
  simpa only [firstPart,add_zero] using! he

theorem backward (h : Arc V S X f) (hg : Allowed g) (hs : Icc s t ⊆ S) (ht : s ≤ t) :
    LinearHeat (t-s) (X t).2 (-(backwards t (lastPart (total V X f)))) (backwards t (lastPart X)) := by
  obtain ⟨_,hp,hk,hz⟩ := arc_zero.mp (arc_total.mp h).1
  have hm : MapsTo (fun r => t-r) (Icc 0 (t-s)) S := by
    intro r hr
    exact hs ⟨by linarith only [hr.2],sub_le_self _ hr.1⟩
  have he : IntegralHeat (Icc 0 (t-s)) (backwards t (lastPart X))
      (-(backwards t (lastPart (total V X f)))) := by
    have hc : Continuous (fun r : ℝ => t-r) := continuous_const.sub continuous_id
    refine ⟨hp.comp hc.continuousOn hm,(hk.comp hc.continuousOn hm).neg,?_⟩
    intro a b hi hl
    have hh : Icc (t-b) (t-a) ⊆ S := by
      intro r hr
      have hr' := hm (hi (show t-r ∈ Icc a b from
        ⟨by linarith only [hr.2],by linarith only [hr.1]⟩))
      simpa using hr'
    simp only [backwards,Pi.neg_apply,intervalIntegral.integral_comp_sub_left,
      intervalIntegral.integral_neg,sub_neg_eq_add]
    exact hz hh (sub_le_sub_left hl _)
  simpa only [backwards_start] using! he.solve hg (sub_nonneg.mpr ht)

theorem from_heat (hg : Allowed g) (hc : ContinuousOn X (Icc 0 t))
    (hf : ContinuousOn f (Icc 0 t)) (hy : LinearHeat t (X 0).1 (firstPart f) (firstPart X))
    (hp : LinearHeat t (X t).2 (-(backwards t (lastPart f))) (backwards t (lastPart X))) :
    Arc 0 (Icc 0 t) X f := by
  refine arc_zero.mpr ⟨integrated hg hy hf.fst,hc.snd,hf.snd,?_⟩
  intro a b hs ht
  have he : Icc (t-b) (t-a) ⊆ Icc 0 t :=
    Icc_subset_Icc (sub_nonneg.mpr (hs (right_mem_Icc.mpr ht)).2)
      (sub_le_self _ (hs (left_mem_Icc.mpr ht)).1)
  have hu := (integrated hg hp (backwards_cont
    (show ContinuousOn (lastPart f) (Icc 0 t) from hf.snd)).neg).2.2 he (sub_le_sub_left ht _)
  simpa only [backwards,Pi.neg_apply,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_neg,sub_neg_eq_add,sub_sub_cancel] using hu

end Arc

end Spectral
end HeatSelection.Switch
