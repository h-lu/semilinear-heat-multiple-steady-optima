module

public import HeatProof.Periods
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Time calculus on a closed segment

The Bochner primitive at every time in the reviewed definition yields
absolute continuity and a genuine derivative almost everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Time

variable {s t T : ℝ}

theorem dt_ae (s t : ℝ) : ∀ᵐ r ∂dt s t, r ∈ Ioo s t := by
  rw [dt, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem dt_ae_closed (s t : ℝ) : ∀ᵐ r ∂dt s t, r ∈ Icc s t :=
  ae_restrict_mem measurableSet_Icc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v y z : ℝ → E}

theorem dt_integrable_iff (hst : s ≤ t) :
    Integrable v (dt s t) ↔ IntervalIntegrable v volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).symm

theorem dt_integral (hst : s ≤ t) (u : ℝ → E) :
    (∫ r, u r ∂dt s t) = ∫ r in s..t, u r := by
  rw [dt, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hst]

theorem dt_integral_add (hst : s ≤ t) (htT : t ≤ T) (h : Integrable u (dt s T)) :
    (∫ r, u r ∂dt s t) + (∫ r, u r ∂dt t T) = ∫ r, u r ∂dt s T := by
  rw [dt_integral hst,dt_integral htT,dt_integral (hst.trans htT)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((dt_integrable_iff hst).mp (h.mono_measure (dt_mono le_rfl htT)))
    ((dt_integrable_iff htT).mp (h.mono_measure (dt_mono hst le_rfl)))

/-- The exact primitive part of the heat graph on a closed segment. -/
def Primitive (s T : ℝ) (y v : ℝ → E) : Prop :=
  Integrable v (dt s T) ∧ ∀ t ∈ Icc s T, y t = y s + ∫ r, v r ∂dt s t

namespace Primitive

theorem restrict (h : Primitive s T y v) {a b : ℝ} (hs : s ≤ a) (ht : b ≤ T) :
    Primitive a b y v := by
  refine ⟨h.1.mono_measure (dt_mono hs ht), fun r hr => ?_⟩
  rw [h.2 r ⟨hs.trans hr.1,hr.2.trans ht⟩, h.2 a ⟨hs,hr.1.trans (hr.2.trans ht)⟩,
    add_assoc, dt_integral_add hs hr.1 (h.1.mono_measure (dt_mono le_rfl (hr.2.trans ht)))]

theorem sub (h : Primitive s T y v) (hz : Primitive s T z u) :
    Primitive s T (y - z) (v - u) := by
  refine ⟨h.1.sub hz.1, fun r hr => ?_⟩
  have he := dt_mono (le_refl s) hr.2
  simp only [Pi.sub_apply, integral_sub (h.1.mono_measure he) (hz.1.mono_measure he)]
  rw [h.2 r hr, hz.2 r hr]
  abel

theorem sub_eq_integral (h : Primitive s T y v) {a b : ℝ} (ha : a ∈ Icc s T) (hb : b ∈ Icc s T) :
    y a - y b = ∫ r in b..a, v r := by
  rw [h.2 a ha, h.2 b hb,add_sub_add_left_eq_sub,dt_integral ha.1,dt_integral hb.1]
  exact intervalIntegral.integral_interval_sub_left
    ((dt_integrable_iff ha.1).mp (h.1.mono_measure (dt_mono le_rfl ha.2)))
    ((dt_integrable_iff hb.1).mp (h.1.mono_measure (dt_mono le_rfl hb.2)))

theorem ac (h : Primitive s T y v) (hT : s ≤ T) :
    AbsolutelyContinuousOnInterval y s T := by
  have hi := (dt_integrable_iff hT).mp h.1
  have hc := hi.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hc ⊢
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := hc ε he
  refine ⟨δ,hδ,fun p hp hl => lt_of_le_of_lt (Finset.sum_le_sum ?_) (hb p hp hl)⟩
  intro i hi'
  obtain ⟨ha,hb⟩ := hp.1 i hi'
  have h1 := hi.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc ha)
  have h2 := hi.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hb)
  rw [uIcc_of_le hT] at ha hb
  rw [dist_eq_norm, Real.dist_eq, h.sub_eq_integral ha hb,
    intervalIntegral.integral_interval_sub_left h1 h2]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem continuous (h : Primitive s T y v) (hT : s ≤ T) : ContinuousOn y (Icc s T) := by
  rw [← uIcc_of_le hT]
  exact (h.ac hT).continuousOn

theorem hasDeriv [CompleteSpace E] (h : Primitive s T y v) (hT : s ≤ T) :
    ∀ᵐ r ∂dt s T, HasDerivAt y (v r) r := by
  have hd := ((dt_integrable_iff hT).mp h.1).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae hd, dt_ae s T] with r hr hst
  have hi := hr (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hst) s left_mem_uIcc
  apply (hi.const_add (y s)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hst.1 hst.2] with x hx
  exact (h.2 x (Ioo_subset_Icc_self hx)).trans (congrArg (y s + ·) (dt_integral hx.1.le v))

theorem ac_sq (h : Primitive s T y v) (hT : s ≤ T) :
    AbsolutelyContinuousOnInterval (fun r => ‖y r‖ ^ 2) s T := by
  have hn : AbsolutelyContinuousOnInterval (fun r => ‖y r‖) s T :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval (h.ac hT)
  simp only [sq]
  exact hn.mul hn

end Primitive
end Time

theorem Derivatives.primitive {s T : ℝ} {y v h : Path g} (hd : Derivatives s T y v h) :
    Primitive s T y v := ⟨hd.1.integrable (by norm_num), hd.2.2.1⟩

end HeatSelection
