module

public import HeatProof.SpatialBound

/-!
# Short control changes and optimal prefix costs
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

theorem Heat.short_change (hy : Heat P T x u y) (hz : Heat P T x v z) (hp : Model P) :
    dist (y T) (z T) ≤ 2 * ∫ r, ‖u r - v r‖ ∂dt 0 T := by
  have hc : ContinuousOn (y-z) (Icc 0 T) := hy.2.2.1.sub hz.2.2.1
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.1) hc.norm
  let R := ‖(y-z) t‖
  have hr : 0 ≤ R := norm_nonneg _
  have hi : Integrable (fun r => ‖u r - v r‖) (dt 0 T) :=
    ((hy.2.1.sub hz.2.1).integrable (by norm_num)).norm
  have ht' := hi.mono_measure (dt_mono le_rfl ht.2)
  have hle : R^2 ≤ ∫ r, 2*R * ‖u r - v r‖ ∂dt 0 t := by
    have h := closed_trace_bound ((hc.norm.pow 2).mono (Icc_subset_Icc le_rfl ht.2))
      (ht'.const_mul (2*R)) ht.1 (by
        intro a ha hat
        obtain ⟨w,hw,hb⟩ := hy.difference hz hp ha hat ht.2
        apply hw.energy_bound hat.le ((ht'.const_mul _).mono_measure (dt_mono ha.le le_rfl))
        filter_upwards [hb,dt_ae_closed a t] with r hr' hrt
        have hm : ‖(y-z) r‖ ≤ R := hmax (Icc_subset_Icc ha.le ht.2 hrt)
        linarith only [hr',mul_nonneg (gap_pos hp.geometry).le (sq_nonneg ‖(y-z) r‖),
          mul_le_mul_of_nonneg_right hm (norm_nonneg (u r-v r))])
    simpa only [Pi.pow_apply,show (y-z) 0 = 0 by rw [Pi.sub_apply,hy.2.2.2.1,hz.2.2.2.1,sub_self],
      norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] using h
  rw [dist_eq_norm]
  apply le_trans (b := R) (hmax (right_mem_Icc.mpr hy.1))
  rcases hr.eq_or_lt with he|hp'
  · rw [← he]
    exact mul_nonneg zero_le_two (integral_nonneg fun _ => norm_nonneg _)
  have h₂ := integral_mono_measure (dt_mono le_rfl ht.2)
    (Eventually.of_forall fun _ => norm_nonneg _) hi
  apply le_of_mul_le_mul_left _ hp'
  rw [integral_const_mul] at hle
  linarith only [hle,mul_le_mul_of_nonneg_left h₂ hr]

def zeroRate (hp : Model P) (R : ℝ) := P.β / 2 * (R + ‖target hp‖)^2

theorem Heat.zero_rate (hz : Heat P T x (fun _ => 0) z) (hp : Model P) (hx : ‖x‖ ≤ R) :
    cost P T (fun _ => 0) z ≤ T*zeroRate hp R := by
  rw [show T*zeroRate hp R = ∫ _ : ℝ, zeroRate hp R ∂dt 0 T by
    rw [integral_const,dt_univ hz.1,sub_zero,smul_eq_mul]]
  apply integral_mono_ae (hz.running_integrable hp) (integrable_const _)
  filter_upwards [dt_ae_closed 0 T] with r hr
  have h₁ := hz.nonexpansive ((Steady.zero hp).heat hp.geometry hz.1) hp hr
  simp only [dist_zero_right] at h₁
  have h₂ := (norm_sub_le (observe g (z r)) (target hp)).trans
    (add_le_add_left ((observe_le _).trans (h₁.trans hx)) _)
  rw [hp.running_eq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (half_pos hp.beta_pos).le

theorem Optimal.tail (hy : Optimal P T x u y) (hp : Model P) (ha : 0 ≤ a) (hat : a ≤ T) :
    Optimal P (T-a) (y a) (offset a u) (offset a y) := by
  exact Optimal.after (a := a) (b := T-a) (x := x) (by simpa using hy) hp ha
    (sub_nonneg.mpr hat)

theorem Heat.norm_cost (hy : Heat P T x u y) (hp : Model P) (K : ℝ) :
    2*K*(∫ r, ‖u r‖ ∂dt 0 T) ≤ cost P T u y / 2 + T * (4*K^2) := by
  have hi := (hy.2.1.integrable (by norm_num)).norm
  have h₁ := ((norm_sq_integrable hy.2.1).div_const 4)
  have h := integral_mono (hi.const_mul (2*K)) (h₁.add (integrable_const (4*K^2)))
    (fun r => show 2*K*‖u r‖ ≤ ‖u r‖^2/4+4*K^2 from by linarith only [sq_nonneg (‖u r‖-4*K)])
  simp only [Pi.add_apply,integral_add h₁ (integrable_const (4*K^2)),integral_div,
    integral_const_mul,integral_const,dt_univ hy.1,sub_zero,smul_eq_mul] at h
  linarith only [h,hy.effort_le hp]

end HeatSelection
