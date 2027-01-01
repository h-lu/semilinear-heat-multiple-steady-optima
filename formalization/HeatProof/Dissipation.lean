module

public import HeatProof.Primitive

/-!
# Integral energy estimates with an initial Hilbert trace

The derivative is used only on compact intervals to the right of zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {s t T k : ℝ} {b : ℝ → ℝ}

theorem weighted_integrable (k : ℝ) (hb : Integrable b (dt s t)) :
    Integrable (fun r => Real.exp (k*r) * b r) (dt s t) := by
  have hc : Continuous (fun r => Real.exp (k*r)) := by fun_prop
  obtain ⟨c,hc'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc s t) hc.continuousOn
  refine hb.bdd_mul hc.aestronglyMeasurable (c := c) ?_
  filter_upwards [dt_ae_closed s t] with r hr using hc' r hr

theorem integral_from_left_continuous (hb : Integrable b (dt s t)) (hst : s ≤ t) :
    ContinuousOn (fun a => ∫ r, b r ∂dt s a) (Icc s t) := by
  have hp : Primitive s t (fun a => ∫ r, b r ∂dt s a) b :=
    ⟨hb,fun r _ => by simp [dt_same]⟩
  exact hp.continuous hst

theorem closed_trace_bound {q : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 t))
    (hb : Integrable b (dt 0 t)) (ht : 0 ≤ t)
    (hp : ∀ a, 0 < a → a < t → q t - q a ≤ ∫ r, b r ∂dt a t) :
    q t - q 0 ≤ ∫ r, b r ∂dt 0 t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [dt_same]
  let A := fun a => ∫ r, b r ∂dt 0 a
  have hc : ContinuousOn (fun a => q a - A a) (Icc 0 t) :=
    hq.sub (integral_from_left_continuous hb ht)
  have hlim := (hc 0 (left_mem_Icc.mpr ht)).tendsto
  rw [nhdsWithin_Icc_eq_nhdsGE h] at hlim
  have hlim' := hlim.mono_left (nhdsWithin_mono (0:ℝ) Ioi_subset_Ici_self)
  have hle : q t - A t ≤ q 0 - A 0 := by
    apply ge_of_tendsto hlim'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with a ha hat
    change 0 < a at ha
    change a < t at hat
    dsimp only [A]
    linarith only [dt_integral_add ha.le hat.le hb, hp a ha hat]
  simpa only [A,dt_same,integral_zero_measure,sub_zero,sub_le_comm] using hle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {y v : ℝ → E}

theorem Primitive.weighted_bound (hy : Primitive s t y v) (hst : s ≤ t)
    (hb : Integrable b (dt s t))
    (hle : ∀ᵐ r ∂dt s t, k * ‖y r‖ ^ 2 + 2 * ⟪y r, v r⟫_ℝ ≤ b r) :
    Real.exp (k*t) * ‖y t‖ ^ 2 - Real.exp (k*s) * ‖y s‖ ^ 2 ≤
      ∫ r, Real.exp (k*r) * b r ∂dt s t := by
  let q := fun r => Real.exp (k*r) * ‖y r‖ ^ 2
  have hc : ContDiff ℝ 1 (fun r => Real.exp (k*r)) := by fun_prop
  have hac : AbsolutelyContinuousOnInterval q s t :=
    hc.contDiffOn.absolutelyContinuousOnInterval.mul (hy.ac_sq hst)
  change q t - q s ≤ _
  rw [← hac.integral_deriv_eq_sub, ← dt_integral hst]
  apply integral_mono_ae ((dt_integrable_iff hst).mpr hac.intervalIntegrable_deriv)
    (weighted_integrable k hb)
  filter_upwards [hy.hasDeriv hst,hle] with r hr he
  have hd : HasDerivAt (fun r => Real.exp (k*r)) (Real.exp (k*r)*k) r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul k).exp
  rw [show deriv q r = _ from (hd.mul hr.norm_sq).deriv]
  linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (k*r)).le]

theorem weighted_trace_bound (hy : ContinuousOn y (Icc 0 t)) (ht : 0 ≤ t)
    (hb : Integrable b (dt 0 t))
    (hp : ∀ s, 0 < s → s < t → ∃ v, Primitive s t y v ∧
      ∀ᵐ r ∂dt s t, k * ‖y r‖ ^ 2 + 2 * ⟪y r,v r⟫_ℝ ≤ b r) :
    Real.exp (k*t) * ‖y t‖ ^ 2 - ‖y 0‖ ^ 2 ≤
      ∫ r, Real.exp (k*r) * b r ∂dt 0 t := by
  let q := fun r => Real.exp (k*r) * ‖y r‖ ^ 2
  have hc : ContinuousOn q (Icc 0 t) := by unfold q; fun_prop
  have H := closed_trace_bound hc (weighted_integrable k hb) ht
  simp only [q, mul_zero,Real.exp_zero,one_mul] at H
  apply H
  intro s hs hst
  obtain ⟨v,hv,he⟩ := hp s hs hst
  exact hv.weighted_bound hst.le (hb.mono_measure (dt_mono hs.le le_rfl)) he

end HeatSelection
