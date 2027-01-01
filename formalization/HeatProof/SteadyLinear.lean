module

public import HeatProof.OptimalSystem

/-!
# Solving the steady linearized problem with the Dirichlet domain
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}

namespace Coefficient
variable (Q : Coefficient K)

theorem act_symm (x a b : H g) : ⟪Q.act x a,b⟫_ℝ = ⟪a,Q.act x b⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Q.act_ae x a,Q.act_ae x b] with ξ ha hb
  rw [Real.inner_apply,Real.inner_apply,ha,hb]
  ring

theorem act_nonneg (x a : H g) : 0 ≤ ⟪a,Q.act x a⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [Q.act_ae x a] with ξ ha
  rw [Pi.zero_apply,Real.inner_apply,ha,← mul_assoc,mul_comm (a ξ),mul_assoc]
  exact mul_nonneg (Q.bounds _).1 (mul_self_nonneg _)

theorem act_other (x a : H g) : Q.other.act x a = K • a - Q.act x a := by
  apply Lp.ext
  filter_upwards [Q.other.act_ae x a, Lp.coeFn_sub (K • a) (Q.act x a),
    Lp.coeFn_smul K a,Q.act_ae x a] with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,h₃,Pi.smul_apply,smul_eq_mul,h₄]
  exact sub_mul _ _ _

theorem elliptic (hg : Allowed g) (x f : H g) :
    ∃ a, Dirichlet a (Q.act x a - f) := by
  choose Y hY using fun b : H g => shift_solve hg Q.nonneg (f + Q.other.act x b)
  have hpos := add_pos_of_pos_of_nonneg (gap_pos hg) Q.nonneg
  let d : NNReal := ⟨K/(gap g+K),div_nonneg Q.nonneg hpos.le⟩
  have hc : ContractingWith d Y := by
    refine ⟨(div_lt_one hpos).mpr (lt_add_of_pos_left K (gap_pos hg)),
      LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    change ‖Y a-Y b‖ ≤ K / (gap g+K) * ‖a-b‖
    rw [div_mul_eq_mul_div,le_div_iff₀' hpos]
    have hh := (hY a).shift_difference (hY b) hg
    rw [add_sub_add_left_eq_sub,Q.other.act_sub] at hh
    exact hh.trans (Q.other.act_le _ _)
  let a := hc.fixedPoint Y
  have he : Y a = a := hc.fixedPoint_isFixedPt
  have hd := hY a
  rw [he,Q.act_other] at hd
  refine ⟨a,?_⟩
  convert hd using 1
  abel

theorem gain (hg : Allowed g) (hd : Dirichlet a (Q.act x a - f)) :
    gap g * ‖a‖ ≤ ‖f‖ := by
  rcases (norm_nonneg a).eq_or_lt with hz|hz
  · rw [← hz,mul_zero];exact norm_nonneg _
  have h := hd.energy hg
  rw [inner_sub_right] at h
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [h,Q.act_nonneg x a,real_inner_le_norm a f]

theorem unique (hg : Allowed g) (hd : Dirichlet a (Q.act x a - f))
    (hd' : Dirichlet b (Q.act x b - f)) : a = b := by
  have h := hd.sub hd'
  rw [sub_sub_sub_comm,Q.act_sub] at h
  have hi := Q.gain hg h
  rw [sub_self,norm_zero] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    ((mul_le_mul_iff_right₀ (gap_pos hg)).mp (hi.trans_eq (mul_zero _).symm)) (norm_nonneg _)))

end Coefficient

end HeatSelection
