module

public import HeatProof.RegularCompact
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Weak and strong limits of space-time fields
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Hilbert

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a b : E} {u v : ℕ → E}

theorem WeakLimit.bounded (hu : WeakLimit u a) : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
  let L := fun n => InnerProductSpace.toDual ℝ E (u n)
  have h (x : E) : ∃ C, ∀ k, ‖L k x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hu x).norm.bddAbove_range
    exact ⟨C,fun k => hC (mem_range_self k)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus h
  exact ⟨C,fun k => by simpa only [L,LinearIsometryEquiv.norm_map] using hC k⟩

theorem WeakLimit.pair (hu : WeakLimit u a) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun k => ⟪u k,v k⟫_ℝ) atTop (𝓝 ⟪a,b⟫_ℝ) := by
  obtain ⟨C,hC⟩ := hu.bounded
  apply (hu b).congr_dist
  have hl : Tendsto (fun k => C * ‖b-v k‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((tendsto_const_nhds (x := b)).sub hv).norm.const_mul C
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hl
  rw [Real.dist_eq,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))

end Hilbert

section Time

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b s t : ℝ}

/-- The state or control class on a time segment. -/
abbrev L2time (s t : ℝ) (E : Type) [NormedAddCommGroup E] := Lp E 2 (dt s t)

/-- Restriction to a smaller time interval is a bounded linear map. -/
def segment (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ha : a ≤ s) (hb : t ≤ b) : L2time a b E →L[ℝ] L2time s t E :=
  let h := dt_mono ha hb
  LinearMap.mkContinuous
    { toFun := fun v => ((Lp.memLp v).mono_measure h).toLp v
      map_add' := by
        intro u v
        apply Lp.ext
        refine MemLp.coeFn_toLp _ |>.trans ?_
        refine ((Lp.coeFn_add u v).filter_mono (ae_mono h)).trans ?_
        exact ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans
          (Lp.coeFn_add _ _).symm
      map_smul' := by
        intro c u
        apply Lp.ext
        refine MemLp.coeFn_toLp _ |>.trans ?_
        refine ((Lp.coeFn_smul c u).filter_mono (ae_mono h)).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
        filter_upwards [((Lp.memLp u).mono_measure h).coeFn_toLp] with r hr
        simp only [Pi.smul_apply, hr, RingHom.id_apply] }
    1 (by
      intro v
      simp only [LinearMap.coe_mk,AddHom.coe_mk,one_mul,Lp.norm_toLp,Lp.norm_def v]
      exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ h))

theorem segment_ae (ha : a ≤ s) (hb : t ≤ b) (v : L2time a b E) :
    ⇑(segment E ha hb v) =ᵐ[dt s t] v :=
  ((Lp.memLp v).mono_measure (dt_mono ha hb)).coeFn_toLp

theorem uniform_time_limit {u : ℕ → ℝ → E} {y : ℝ → E}
    (hu : ∀ n, MemLp (u n) 2 (dt s t)) (hy : MemLp y 2 (dt s t))
    (hl : TendstoUniformlyOn u y atTop (Icc s t)) :
    Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hy.toLp y)) := by
  let v n := (hu n).toLp (u n) - hy.toLp y
  have he (n : ℕ) : ‖v n‖ ^ 2 = ∫ r, ‖u n r - y r‖ ^ 2 ∂dt s t := by
    rw [norm_sq_L2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hu n).toLp _) (hy.toLp _),(hu n).coeFn_toLp,
      hy.coeFn_toLp] with r h1 h2 h3
    simp only [v,h1,Pi.sub_apply,h2,h3]
  have hc : Tendsto (fun n => ∫ r, ‖u n r - y r‖ ^ 2 ∂dt s t) atTop (𝓝 0) := by
    rw [← integral_zero (μ := dt s t) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Eventually.of_forall fun n =>
        (norm_sq_integrable ((hu n).sub hy)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl 1 zero_lt_one] with n hn
      filter_upwards [dt_ae_closed s t] with r hr
      have hb := hn r hr
      rw [dist_comm,dist_eq_norm] at hb
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) hb.le
    · filter_upwards [dt_ae_closed s t] with r hr
      simpa using ((hl.tendsto_at hr).sub_const (y r)).norm.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← he,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hc.sqrt

end Time
end HeatSelection
