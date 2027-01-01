module

public import HeatProof.NashDecay

/-!
# Integrable smoothing and a dual estimate for distributed forcing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

namespace LinearHeat

theorem norm_window (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x)
    (ht : T ≤ 1) : (∫ r, ‖y r‖ ∂dt (T/2) T) ≤ nashFactor g * mass x * fourth (T/2) := by
  have h₁ := half_le_self hy.nonneg
  have h₀ := div_nonneg hy.nonneg zero_le_two
  apply le_trans _ ((hy.restrict h₀ h₁).smoothing hg hx (h₁.trans ht))
  rw [show T/2 * ‖y (T/2)‖ = ∫ _ : ℝ, ‖y (T/2)‖ ∂dt (T/2) T by
    rw [integral_const,dt_univ h₁,smul_eq_mul];ring]
  refine integral_mono_ae (hy.continuous.norm.mono
    (Icc_subset_Icc h₀ le_rfl)).integrableOn_Icc (integrable_const _) ?_
  filter_upwards [dt_ae_closed (T/2) T] with r hr using hy.norm_anti hg h₀ hr.1 hr.2

theorem norm_integral (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x)
    (ht : T ≤ 1) : (∫ r, ‖y r‖ ∂dt 0 T) ≤ 10*nashFactor g * mass x * fourth T := by
  let M := nashFactor g * mass x
  let f (r : ℝ) := (∫ t, ‖y t‖ ∂dt 0 r) - 10*M*fourth r
  have hi : Integrable (fun t => ‖y t‖) (dt 0 T) := hy.continuous.norm.integrableOn_Icc
  have hc : ContinuousOn f (Icc 0 T) :=
    (integral_from_left_continuous hi hy.nonneg).sub (continuous_const.mul fourth_continuous).continuousOn
  have hM : 0 ≤ M := mul_nonneg (nashFactor_pos g).le (mass_nonneg x)
  have hstep (r : ℝ) (hr : r ∈ Icc 0 T) : f r ≤ f (r/2) := by
    have h₁ := half_le_self hr.1
    have h₂ := div_nonneg hr.1 zero_le_two
    have h₃ := (hy.restrict hr.1 hr.2).norm_window hg hx (hr.2.trans ht)
    have h₄ := dt_integral_add h₂ h₁ (hi.mono_measure (dt_mono le_rfl hr.2))
    have h₅ := mul_le_mul_of_nonneg_left (fourth_half hr.1) hM
    change _ ≤ M * fourth (r/2) at h₃
    unfold f
    linarith only [h₃,h₄,h₅]
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.nonneg) hc
  have hmax (n : ℕ) : f r ≤ f ((1 / 2 : ℝ)^n * r) ∧ (1 / 2 : ℝ)^n * r ∈ Icc 0 T := by
    induction n with
    | zero => simpa using (show f r ≤ f r ∧ r ∈ Icc 0 T from ⟨le_rfl,hr⟩)
    | succ n ih =>
      rw [pow_succ,show (1 / 2 : ℝ)^n * (1/2) * r = (1 / 2 : ℝ)^n*r/2 by ring]
      exact ⟨ih.1.trans (hstep _ ih.2),div_nonneg ih.2.1 zero_le_two,
        (half_le_self ih.2.1).trans ih.2.2⟩
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const r
  rw [zero_mul] at hl
  have hlim := (hc 0 (left_mem_Icc.mpr hy.nonneg)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun n => (hmax n).2⟩)
  have h : f T ≤ f 0 := (hm (right_mem_Icc.mpr hy.nonneg)).trans
    (ge_of_tendsto hlim (Eventually.of_forall fun n => (hmax n).1))
  have hz : f 0 = 0 := by simp [f,dt_same,fourth]
  rw [hz] at h
  rw [mul_assoc 10 (nashFactor g) (mass x)]
  exact sub_nonpos.mp h

theorem force_pair {M : ℝ} (hy : LinearHeat T x W y) (hz : LinearHeat T c 0 z)
    (hg : Allowed g) (hc : Positive c) (ht : T ≤ 1)
    (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    ⟪y T,c⟫_ℝ ≤ ⟪x,z T⟫_ℝ + M*(10*nashFactor g*mass c*fourth T) := by
  rw [hy.dual hz]
  apply add_le_add_right
  have hi : Integrable (fun r => ‖z (T-r)‖) (dt 0 T) :=
    (backwards_cont hz.continuous).norm.integrableOn_Icc
  have he : (∫ r, ‖z (T-r)‖ ∂dt 0 T) = ∫ r, ‖z r‖ ∂dt 0 T :=
    (backwards_whole T).integral_comp (MeasurableEquiv.subLeft T).measurableEmbedding
      (fun r => ‖z r‖)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hz.norm_integral hg hc ht) hM)
  rw [← he,← integral_const_mul]
  apply integral_mono_ae (dt_inner_integrable hy.forcing (dt_memLp (backwards_cont hz.continuous) _))
    (hi.const_mul _)
  filter_upwards [hm] with r hr using ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

end LinearHeat
end HeatSelection
