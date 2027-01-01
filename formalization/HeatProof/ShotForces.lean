module

public import HeatProof.Shot

/-!
Bounds for the right hand sides independent of horizon
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}


open Bounds
variable {A B : ℝ} {z : E g}

structure Slim (w : D.Well) : Prop where
  size : w.ε ≤ 1/8
  small : w.β ≤ w.ε

theorem slim_small (D : Datum g) : ForSmall (D := D) Slim := by
  have hd := D.drop.choose_spec.1
  refine ⟨min (1/8) D.drop.choose⁻¹,by positivity,?_⟩
  intro w hw
  obtain ⟨he,hb⟩ := lt_min_iff.mp hw
  have hh := mul_le_mul_of_nonneg_left hb.le hd.le
  rw [mul_inv_cancel₀ hd.ne'] at hh
  refine ⟨he.le,w.range.strict.le.trans ?_⟩
  rw [sq,← mul_assoc]
  exact mul_le_of_le_one_left w.ep.le hh

theorem drive_bound (ha : BoundedBy z.1 A) (hb : BoundedBy z.2 B) (hn : 0 ≤ B) :
    BoundedBy (w.params.drive z) (B + w.ε*A) := by
  refine BoundedBy.sub ?_ ?_
  · filter_upwards [inside_ae D.hg z.2,hb] with ξ he hh
    rw [he]
    by_cases hi : ξ ∈ actuator g
    · rwa [indicator_of_mem hi,one_mul]
    rw [indicator_of_notMem hi,zero_mul,abs_zero]
    exact hn
  filter_upwards [Lp.coeFn_smul w.ε (Shape z.1),Shape_ae z.1,ha] with ξ hs he hh
  change |(w.ε • Shape z.1) ξ| ≤ _
  rw [hs,Pi.smul_apply,smul_eq_mul,he,abs_mul,abs_of_pos w.ep,
    abs_of_nonneg (shape_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((shape_le _).trans hh) w.ep.le

theorem load_bound (hw : w.Slim) (hz : PairBound z A) :
    BoundedBy (w.params.load z) (ceilingN D+2*w.ε*A) := by
  filter_upwards [w.params.load_ae z,hz.1,hz.2,n_upper w] with ξ he ha hb hn
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  have ha' : |(exterior g).indicator (fun _ => (1:ℝ)) ξ| ≤ 1 := by
    by_cases hi : ξ ∈ exterior g <;> simp [hi]
  simp only [params,abs_mul,abs_of_pos w.bp,abs_of_pos w.ep,abs_of_pos w.l_pos,abs_of_nonneg (D.pos _)]
  have h₁ := mul_le_of_le_one_right (w.n_nn ξ) (slope_bound (z.1 ξ))
  have h₂ := mul_le_mul (mul_le_of_le_one_right w.bp.le ha' |>.trans hw.small)
    ha (abs_nonneg _) w.ep.le
  have h₃ := mul_le_mul (mul_le_of_le_one_right w.ep.le (slope_bound (z.1 ξ)))
    hb (abs_nonneg _) w.ep.le
  unfold n at h₁ hn
  linarith only [h₁,h₂,h₃,hn]

end Datum.Well
end HeatSelection.Switch
