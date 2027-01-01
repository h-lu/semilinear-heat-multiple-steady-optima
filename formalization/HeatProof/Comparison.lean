module

public import HeatProof.Evolution

/-!
# Stability for all pairs of admissible heat paths

The estimate is uniform in the final horizon and there is no bound on the
range or derivative of the reaction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x a : H g} {y z : Path g} {u w : Input g}

theorem Heat.difference (hy : Heat P T x u y) (hz : Heat P T a w z) (hp : Model P)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ∃ v, Primitive s t (y-z) v ∧ ∀ᵐ r ∂dt s t,
      gap g * ‖(y-z) r‖ ^ 2 + ⟪(y-z) r,v r⟫_ℝ ≤ ‖(y-z) r‖ * ‖u r - w r‖ := by
  obtain ⟨v,hv,_,hd⟩ := (hy.balance hp.geometry hs hst ht).drift
  obtain ⟨v',hv',_,hd'⟩ := (hz.balance hp.geometry hs hst ht).drift
  refine ⟨v-v',hv.sub hv',?_⟩
  filter_upwards [hd,hd'] with r hr hr'
  have he := hr.monotone hr' hp
  rw [sub_sub_sub_comm,inner_sub_right] at he
  apply le_trans (le_sub_iff_add_le.mp he)
  simp only [force,← map_sub,Pi.sub_apply]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
    rw [LinearIsometry.norm_map]))

theorem young_sq (k X Y Z : ℝ) (hk : 0 < k) (h : k * X ^ 2 + Z ≤ X * Y) :
    k * X ^ 2 + 2 * Z ≤ Y ^ 2 / k := by
  apply (le_div_iff₀ hk).mpr
  linarith only [mul_le_mul_of_nonneg_left h hk.le,sq_nonneg (k*X-Y)]

theorem Heat.stability (hy : Heat P T x u y) (hz : Heat P T a w z) (hp : Model P)
    (ht : t ∈ Icc 0 T) :
    Real.exp (gap g*t) * ‖y t-z t‖ ^ 2 - ‖x-a‖ ^ 2 ≤
      ∫ r, Real.exp (gap g*r) * (‖u r-w r‖ ^ 2 / gap g) ∂dt 0 t := by
  have hi := (norm_sq_integrable (hy.2.1.sub hz.2.1)).mono_measure (dt_mono le_rfl ht.2)
  rw [← hy.2.2.2.1, ← hz.2.2.2.1]
  apply weighted_trace_bound (y := y-z)
    ((hy.2.2.1.sub hz.2.2.1).mono (Icc_subset_Icc le_rfl ht.2)) ht.1 (hi.div_const (gap g))
  intro s hs hst
  obtain ⟨v,hv,hd⟩ := hy.difference hz hp hs hst ht.2
  exact ⟨v,hv,hd.mono fun _ h => young_sq _ _ _ _ (gap_pos hp.geometry) h⟩

theorem Heat.dissipation (hy : Heat P T x u y) (hz : Heat P T a w z) (hp : Model P)
    (ht : t ∈ Icc 0 T) :
    ‖y t-z t‖ ^ 2 + gap g * (∫ r, ‖y r-z r‖ ^ 2 ∂dt 0 t) ≤ ‖x-a‖ ^ 2 +
      (∫ r, ‖u r-w r‖ ^ 2 ∂dt 0 t) / gap g := by
  have hi := (norm_sq_integrable (hy.2.1.sub hz.2.1)).mono_measure (dt_mono le_rfl ht.2)
  have hc : ContinuousOn (y-z) (Icc 0 t) :=
    (hy.2.2.1.sub hz.2.2.1).mono (Icc_subset_Icc le_rfl ht.2)
  have hj : Integrable (fun r => ‖(y-z) r‖ ^ 2) (dt 0 t) :=
    (hc.norm.pow 2).integrableOn_Icc
  have hb := (hi.div_const (gap g)).sub (hj.const_mul (gap g))
  have H := weighted_trace_bound (k := 0) hc ht.1 hb
  simp only [Pi.sub_apply,zero_mul,Real.exp_zero,one_mul,zero_add,hy.2.2.2.1,hz.2.2.2.1] at H
  have he : ∀ s, 0 < s → s < t → ∃ v, Primitive s t (y-z) v ∧
      ∀ᵐ r ∂dt s t, 2 * ⟪y r-z r,v r⟫_ℝ ≤
        ‖u r-w r‖ ^ 2 / gap g - gap g * ‖y r-z r‖ ^ 2 := by
    intro s hs hst
    obtain ⟨v,hv,hd⟩ := hy.difference hz hp hs hst ht.2
    exact ⟨v,hv,hd.mono fun _ h => le_sub_iff_add_le'.mpr
      (young_sq _ _ _ _ (gap_pos hp.geometry) h)⟩
  specialize H he
  simp only [Pi.sub_apply] at hi hj
  rw [integral_sub (hi.div_const (gap g)) (hj.const_mul (gap g)), integral_div,
      integral_const_mul] at H
  linarith only [H]

theorem Heat.contract_sq (hy : Heat P T x u y) (hz : Heat P T a w z) (hp : Model P)
    (ht : t ∈ Icc 0 T) (he : u =ᵐ[dt 0 t] w) :
    Real.exp (2*gap g*t) * ‖y t-z t‖ ^ 2 ≤ ‖x-a‖ ^ 2 := by
  have hc : ContinuousOn (y-z) (Icc 0 t) :=
    (hy.2.2.1.sub hz.2.2.1).mono (Icc_subset_Icc le_rfl ht.2)
  have hi : Integrable (fun _ => (0:ℝ)) (dt 0 t) := integrable_zero _ _ _
  have H := weighted_trace_bound (k := 2*gap g) hc ht.1 hi
  simp only [Pi.sub_apply,hy.2.2.2.1,hz.2.2.2.1,mul_zero,integral_zero,sub_nonpos] at H
  apply H
  intro s hs hst
  obtain ⟨v,hv,hd⟩ := hy.difference hz hp hs hst ht.2
  refine ⟨v,hv,?_⟩
  filter_upwards [hd,ae_mono (dt_mono hs.le (le_refl t)) he] with r hr her
  simp only [Pi.sub_apply,her,sub_self,norm_zero,mul_zero] at hr
  linarith only [hr]

end HeatSelection
