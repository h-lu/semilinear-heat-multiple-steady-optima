module

public import HeatProof.RegularPath

/-!
# Uniform bounds from a Hilbert-space initial datum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {ε s t T : ℝ} {hp : Model P} {he : 0 < ε}
    {x a : H g} {W y z : Path g}
variable {M : ℝ}

def strength (g : Geometry) : ℝ := min (gap g) 1 / 2

theorem strength_pos (hg : Allowed g) : 0 < strength g :=
  div_pos (lt_min (gap_pos hg) zero_lt_one) two_pos

theorem yosida_coercive (hp : Model P) (he : 0 < ε) (hε : ε ≤ 1) (x : H g) :
    strength g * ‖x‖^2 ≤ ⟪x,yosida hp he x⟫_ℝ := by
  let a := resolve hp he x
  let b := yosida hp he x
  have hd : Drift P a b := resolve_graph _ _ _
  have hx : a + ε • b = x := resolve_add _ _ _
  have hi : ⟪x,b⟫_ℝ = ⟪a,b⟫_ℝ + ε * ‖b‖ ^ 2 := by
    rw [← hx,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hb : ‖x‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖ε • b‖ ^ 2 := by
    rw [← hx,norm_add_sq_real]
    have h := sq_nonneg ‖a - ε • b‖
    rw [norm_sub_sq_real] at h
    linarith only [h]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_pow] at hb
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (gap g) (1:ℝ)) (sq_nonneg ‖a‖)
  have h2 : min (gap g) 1 * ε ^ 2 ≤ ε := by
    apply (mul_le_of_le_one_left (sq_nonneg ε) (min_le_right _ _)).trans
    exact pow_le_of_le_one he.le hε (by decide)
  change strength g * ‖x‖^2 ≤ ⟪x,b⟫_ℝ
  have h3 := mul_le_mul_of_nonneg_left hb (strength_pos hp.geometry).le
  unfold strength at *
  linarith only [hi,h3,h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖b‖),hd.coercive hp]

theorem velocity_dissipation (hp : Model P) (he : 0 < ε) (hε : ε ≤ 1) (x w : H g) :
    2 * ⟪x,w - yosida hp he x⟫_ℝ ≤ ‖w‖^2 / strength g - envelope hp he x := by
  have hs := strength_pos hp.geometry
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm x w)
  have hy : 2*‖x‖*‖w‖ ≤ strength g * ‖x‖^2 + ‖w‖^2 / strength g := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hs]
    linarith only [sq_nonneg (strength g * ‖x‖ - ‖w‖)]
  rw [inner_sub_right]
  linarith only [hi,hy,yosida_coercive hp he hε x,envelope_le hp he x]

def smoothBound (g : Geometry) (x : H g) (M s : ℝ) :=
  (‖x‖^2 + M / strength g) / s + M/2

namespace RegularPath

theorem work_le (hy : RegularPath hp he T x W y)
    (hW : (∫ r, ‖W r‖^2 ∂dt 0 T) ≤ M) (hs : 0 ≤ s) (ht : t ≤ T) :
    (∫ r, ‖W r‖^2 ∂dt s t) ≤ M :=
  (integral_mono_measure (dt_mono hs ht) (Eventually.of_forall fun _ => sq_nonneg _)
    (norm_sq_integrable hy.forcing)).trans hW

theorem energy_integral (hy : RegularPath hp he T x W y) (hε : ε ≤ 1)
    (hW : (∫ r, ‖W r‖^2 ∂dt 0 T) ≤ M) (ht : t ∈ Icc 0 T) :
    ‖y t‖^2 + (∫ r, envelope hp he (y r) ∂dt 0 t) ≤ ‖x‖^2 + M / strength g := by
  have hw := ((norm_sq_integrable hy.forcing).mono_measure (dt_mono le_rfl ht.2)).div_const
    (strength g)
  have hc : Integrable (fun r => envelope hp he (y r)) (dt 0 t) :=
    ((envelope_continuous hp he).comp_continuousOn
      (hy.continuous.mono (Icc_subset_Icc le_rfl ht.2))).integrableOn_Icc
  have hi : Integrable (fun r => ‖W r‖^2 / strength g - envelope hp he (y r)) (dt 0 t) :=
    hw.sub hc
  have h := (hy.primitive.restrict (le_refl 0) ht.2).energy_bound ht.1 hi
    (Eventually.of_forall fun r => velocity_dissipation hp he hε _ _)
  rw [integral_sub hw hc,integral_div,hy.initial] at h
  linarith only [h, div_le_div_of_nonneg_right (hy.work_le hW le_rfl ht.2)
    (strength_pos hp.geometry).le]

theorem dissipation (hy : RegularPath hp he T x W y)
    (hW : (∫ r, ‖W r‖^2 ∂dt 0 T) ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    2 * envelope hp he (y t) + (∫ r, ‖velocity hp he W y r‖ ^ 2 ∂dt s t) ≤
      2 * envelope hp he (y s) + M := by
  have hi : 0 ≤ ∫ r, ‖yosida hp he (y r)‖ ^ 2 ∂dt s t := integral_nonneg fun _ => sq_nonneg _
  linarith only [hy.identity hs hst ht,hy.work_le hW hs ht,hi]

theorem energy_le (hy : RegularPath hp he T x W y) (hε : ε ≤ 1)
    (hW : (∫ r, ‖W r‖^2 ∂dt 0 T) ≤ M) (hs : 0 < s) (ht : s ≤ T) :
    envelope hp he (y s) ≤ smoothBound g x M s := by
  have hc : Integrable (fun r => envelope hp he (y r)) (dt 0 s) :=
    ((envelope_continuous hp he).comp_continuousOn
      (hy.continuous.mono (Icc_subset_Icc le_rfl ht))).integrableOn_Icc
  have hb : (∫ _ : ℝ, envelope hp he (y s) - M/2 ∂dt 0 s) ≤
      (∫ r, envelope hp he (y r) ∂dt 0 s) := by
    apply integral_mono_ae (integrable_const _) hc
    filter_upwards [dt_ae_closed 0 s] with r hr
    have hi : 0 ≤ ∫ z, ‖velocity hp he W y z‖ ^ 2 ∂dt r s := integral_nonneg fun _ => sq_nonneg _
    linarith only [hy.dissipation hW hr.1 hr.2 ht,hi]
  rw [integral_const,dt_univ hs.le,sub_zero,smul_eq_mul] at hb
  rw [smoothBound,← sub_le_iff_le_add,le_div_iff₀ hs]
  linarith only [hb,hy.energy_integral hε hW ⟨hs.le,ht⟩,sq_nonneg ‖y s‖]

theorem rate_le (hy : RegularPath hp he T x W y) (hε : ε ≤ 1)
    (hW : (∫ r, ‖W r‖^2 ∂dt 0 T) ≤ M) (hs : 0 < s) (ht : s ≤ T) :
    (∫ r, ‖velocity hp he W y r‖ ^ 2 ∂dt s T) ≤ 2*smoothBound g x M s + M := by
  linarith only [hy.dissipation hW hs.le ht le_rfl,hy.energy_le hε hW hs ht,
    envelope_nonneg hp he (y T)]

end RegularPath
end HeatSelection
