module

public import HeatProof.CubicArc

/-!
# A collar bound independent of the size of the steady input
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem derivative (hu : Primitive a b u v) (hv : ContinuousOn v (Icc a b))
    (ht : t ∈ Ioo a b) : HasDerivAt u (v t) t := by
  have hc := hv.mono (Ioo_subset_Icc_self (a := a) (b := b))
  have hi := (dt_integrable_iff ht.1.le).mp (hu.1.mono_measure (dt_mono le_rfl ht.2.le))
  have h := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (hc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  apply (h.const_add (u a)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  rw [hu.2 r hr,dt_integral hr.1]

theorem Arc.deriv (hy : Arc l u v) (ht : t ∈ Ioo 0 l) : HasDerivAt u (v t) t :=
  derivative hy.first (hy.slope (ht.1.trans ht.2).le) ht

theorem Arc.abs_lower (hy : Arc l u v) (ht : t ∈ Icc 0 l) : |v 0| *t ≤ |u t| := by
  rcases le_total 0 (v 0) with h|h
  · rw [abs_of_nonneg h];exact (hy.lower h ht).trans (le_abs_self _)
  rw [abs_of_nonpos h]
  exact (hy.neg.lower (neg_nonneg.mpr h) ht).trans (neg_le_abs _)

theorem Arc.wall_bound_pos (hy : Arc l u v) (h₀ : 0 ≤ v 0) (ht : t ∈ Icc 0 l) :
    (l-t)*u t ≤ 2 := by
  have hl := ht.1.trans ht.2
  have hc : ContinuousOn (fun x => (l-x)*u x) (Icc 0 l) :=
    (continuousOn_const.sub continuousOn_id).mul (hy.cont hl)
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl) hc
  refine (hm ht).trans ?_
  change (l-s)*u s ≤ 2
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,hy.wall,mul_zero];norm_num
  rcases hs.2.eq_or_lt with h'|h'
  · rw [h',sub_self,zero_mul];norm_num
  have h₁ := (hm.isLocalMax (Icc_mem_nhds h h')).hasDerivAt_eq_zero
    (((hasDerivAt_id' s).const_sub l).mul (hy.deriv ⟨h,h'⟩))
  have hv := h₀.trans ((hy.order h₀ hl).2 (left_mem_Icc.mpr hl) hs hs.1)
  have h₂ : u s^2 ≤ 2*v s := by
    have h := hy.energy hs
    nlinarith only [h,sq_nonneg (v 0),sq_nonneg (u s^2-2*v s),sq_nonneg (u s),
      sq_nonneg (v s),hv]
  by_cases hu : u s ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hu).trans zero_le_two
  apply le_of_mul_le_mul_right _ (not_le.mp hu)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs.2)]

theorem Arc.wall_bound (hy : Arc l u v) (ht : t ∈ Icc 0 l) : (l-t)*|u t| ≤ 2 := by
  rcases le_total 0 (v 0) with h|h
  · rw [abs_of_nonneg ((mul_nonneg h ht.1).trans (hy.lower h ht))]
    exact hy.wall_bound_pos h ht
  have hn := neg_nonneg.mpr h
  rw [abs_of_nonpos (neg_nonneg.mp ((mul_nonneg hn ht.1).trans (hy.neg.lower hn ht)))]
  exact hy.neg.wall_bound_pos hn ht

end HeatSelection.Cubic
