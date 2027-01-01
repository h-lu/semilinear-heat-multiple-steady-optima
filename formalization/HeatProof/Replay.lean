module

public import HeatProof.Join

/-!
# Horizon-independent cost of replaying a control from another state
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

def StateBound (y : Path g) (T S : ℝ) : Prop := ∀ t ∈ Icc 0 T, ‖y t‖ ≤ S

theorem StateBound.nonneg (h : StateBound y T S) (ht : 0 ≤ T) : 0 ≤ S :=
  (norm_nonneg _).trans (h _ (left_mem_Icc.mpr ht))

theorem StateBound.part (h : StateBound y T S) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    StateBound (offset a y) (b-a) S :=
  fun r hr => h _ (Icc_subset_Icc ha hb (offset_range hab r hr))

theorem StateBound.restrict (h : StateBound y T S) (ht : t ≤ T) :
    StateBound y t S := fun _ hr => h _ (Icc_subset_Icc le_rfl ht hr)

theorem StateBound.mono (h : StateBound y T S) (hs : S ≤ R) : StateBound y T R :=
  fun _ ht => (h _ ht).trans hs

theorem Heat.max_state (hy : Heat P T x u y) :
    ∃ t ∈ Icc 0 T, StateBound y T ‖y t‖ :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.1) hy.2.2.1.norm

theorem exp_integral_le (ht : 0 ≤ T) (ha : 0 < a) :
    (∫ r, Real.exp (-(a*r)) ∂dt 0 T) ≤ 1/a := by
  have hf (r : ℝ) : HasDerivAt (fun t => -Real.exp (-(a*t))/a) (Real.exp (-(a*r))) r := by
    convert ((((hasDerivAt_id' r).const_mul a).neg.exp).neg.div_const a) using 1
    field_simp
    rfl
  rw [dt_integral ht,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hf r)
    ((show Continuous (fun r => Real.exp (-(a*r))) by fun_prop).intervalIntegrable _ _)]
  simp only [mul_zero,neg_zero,Real.exp_zero,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [Real.exp_pos (-(a*T))]) ha.le

theorem Model.running_diff (hp : Model P) (u : U g) (hx : ‖x‖ ≤ S) (hd : dist x c ≤ D) :
    |running P x u - running P c u| ≤ P.β * (S + ‖target hp‖ + D) * dist x c := by
  have h1 : ‖observe g x - target hp‖ ≤ S + ‖target hp‖ :=
    (norm_sub_le _ _).trans (add_le_add_left ((observe_le _).trans hx) _)
  have h2 : ‖observe g c - target hp‖ ≤ S + ‖target hp‖ + D := by
    apply (norm_sub_le _ _).trans
    have h : ‖c‖ ≤ dist x c + ‖x‖ := by simpa only [dist_zero_right,dist_comm c x] using dist_triangle c x (0:H g)
    linarith only [observe_le c,h,hx,hd]
  have h3 : |‖observe g x - target hp‖ - ‖observe g c - target hp‖| ≤ dist x c := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub_sub_sub_cancel_right,← map_sub,dist_eq_norm]
    exact observe_le _
  have hd' := dist_nonneg.trans hd
  rw [hp.running_eq,hp.running_eq,add_sub_add_left_eq_sub,← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_pos (half_pos hp.beta_pos),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [← mul_assoc]
  have hi : ‖observe g x - target hp‖ + ‖observe g c - target hp‖ ≤ 2*(S+‖target hp‖+D) :=
    by linarith only [h1,h2,hd']
  have hi' := mul_le_mul_of_nonneg_left hi hp.beta_pos.le
  exact mul_le_mul (by linarith only [hi']) h3 (abs_nonneg _)
    (mul_nonneg hp.beta_pos.le (by linarith only [hd',h1,norm_nonneg (observe g x - target hp)]))

theorem Heat.replay (hy : Heat P T x u y) (hz : Heat P T c u z) (hp : Model P)
    (hs : StateBound y T S) (hd : dist x c ≤ D) :
    |cost P T u y - cost P T u z| ≤ P.β / gap g * (S + ‖target hp‖ + D) * dist x c := by
  let A := P.β * (S + ‖target hp‖ + D)
  have hA : 0 ≤ A := mul_nonneg hp.beta_pos.le
    (add_nonneg (add_nonneg (hs.nonneg hy.1) (norm_nonneg _)) (dist_nonneg.trans hd))
  unfold cost
  rw [← integral_sub (hy.running_integrable hp) (hz.running_integrable hp)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ r, A * (Real.exp (-(gap g*r))*dist x c) ∂dt 0 T := by
      refine integral_mono_ae ((hy.running_integrable hp).sub (hz.running_integrable hp)).abs
        ((show Continuous (fun r => A*(Real.exp (-(gap g*r))*dist x c)) by fun_prop).continuousOn.integrableOn_Icc) ?_
      filter_upwards [dt_ae_closed 0 T] with r hr
      exact (hp.running_diff (u r) (hs _ hr) ((hy.nonexpansive hz hp hr).trans hd)).trans
        (mul_le_mul_of_nonneg_left (hy.contract hz hp hr EventuallyEq.rfl) hA)
    _ ≤ A * (1 / gap g * dist x c) := by
      rw [integral_const_mul, integral_mul_const]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (exp_integral_le hy.1 (gap_pos hp.geometry)) dist_nonneg) hA
    _ = _ := by unfold A; ring

end HeatSelection
