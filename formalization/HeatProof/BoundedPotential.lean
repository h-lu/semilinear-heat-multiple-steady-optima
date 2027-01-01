module

public import HeatProof.WallCap

/-!
# Space and time bounds for nonnegative potentials
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}

namespace Coefficient
variable (Q : Coefficient K)

theorem bound (hg : Allowed g) (ha : 0 ≤ A) (h₀ : p 0 = 0)
    (hd : Derivatives 0 T p v h)
    (he : ∀ᵐ r ∂dt 0 T, v r - h r + Q.act (y r) (p r) = W r)
    (hb : ∀ᵐ r ∂dt 0 T, BoundedBy (W r) A) (ht : t ∈ Icc 0 T) :
    BoundedBy (p t) (A*g.R^2) := by
  have hh : ∀ᵐ r ∂dt 0 T, ∀ᵐ ξ ∂dx g,
      |v r ξ - h r ξ + Q.val (y r ξ) * p r ξ| ≤ A := by
    filter_upwards [he,hb] with r hr hw
    rw [← hr] at hw
    filter_upwards [hw,Lp.coeFn_add (v r - h r) (Q.act (y r) (p r)),
      Lp.coeFn_sub (v r) (h r),Q.act_ae (y r) (p r)] with ξ h₁ h₂ h₃ h₄
    simpa only [h₂,Pi.add_apply,h₃,Pi.sub_apply,h₄] using h₁
  have hu := hd.upper_wall hg ha h₀ (by
    filter_upwards [hh] with r hr
    filter_upwards [hr] with ξ hξ
    intro hpos
    linarith only [(abs_le.mp hξ).2,mul_nonneg (Q.bounds (y r ξ)).1 hpos.le]) ht
  have hl := hd.neg.upper_wall hg ha (by rw [Pi.neg_apply,h₀,neg_zero]) (by
    filter_upwards [hh] with r hr
    filter_upwards [hr,Lp.coeFn_neg (p r),Lp.coeFn_neg (v r),Lp.coeFn_neg (h r)]
      with ξ hξ h₁ h₂ h₃
    simp only [Pi.neg_apply,h₁,h₂,h₃,neg_pos]
    intro hpos
    linarith only [(abs_le.mp hξ).1,mul_nonpos_of_nonneg_of_nonpos
      (Q.bounds (y r ξ)).1 hpos.le]) ht
  filter_upwards [hl,hu,Lp.coeFn_neg (p t)] with ξ h₁ h₂ h₃
  rw [Pi.neg_apply,h₃,Pi.neg_apply] at h₁
  exact abs_le.mpr ⟨neg_le.mp h₁,h₂⟩

theorem solve_bounded (hg : Allowed g) (ht : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T)) (hw : ContinuousOn W (Icc 0 T))
    (ha : 0 ≤ A) (hb : ∀ᵐ r ∂dt 0 T, BoundedBy (W r) A) :
    ∃ p v h, p 0 = 0 ∧ Derivatives 0 T p v h ∧
      (∀ᵐ t ∂dt 0 T, v t - h t + Q.act (y t) (p t) = W t) ∧
      (∀ t ∈ Icc 0 T, BoundedBy (p t) (A*g.R^2)) ∧
      (∫ r, ‖v r‖^2 ∂dt 0 T) ≤ (A*‖ones g‖ + K*(A*g.R^2*‖ones g‖))^2*T := by
  obtain ⟨p,v,h,h₀,hd,he,hm⟩ := Q.solve hg ht hy (dt_memLp hw 2)
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) := Q.bound hg ha h₀ hd he hb ht
  refine ⟨p,v,h,h₀,hd,he,hp,hm.trans ?_⟩
  have hi := norm_sq_integrable (dt_memLp
    (hw.add (Q.other.cont_path hy (hd.primitive.continuous ht))) 2)
  refine (integral_mono_ae hi (integrable_const
    ((A*‖ones g‖ + K*(A*g.R^2*‖ones g‖))^2)) ?_).trans_eq ?_
  · filter_upwards [hb,dt_ae_closed 0 T] with r hr ht
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add hr.norm_le
      ((Q.other.act_le _ _).trans (mul_le_mul_of_nonneg_left (hp r ht).norm_le Q.nonneg)))
  rw [integral_const,dt_univ ht,sub_zero,smul_eq_mul,mul_comm]

end Coefficient

end HeatSelection
