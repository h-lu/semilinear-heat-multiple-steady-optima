module

public import HeatProof.StateWall

/-!
# Weighted convergence of the shifted adjoint up to the boundary
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


theorem AxisLimit.free_uniform (h : AxisLimit w u) :
    UniformH (fun n => (w n).freeLoad) (-(D.threshold • D.mulN D.Y)) := by
  obtain ⟨C,hC,hw⟩ := D.weight_bound
  obtain ⟨b,hb,hA⟩ := h.a
  let K := size g
  have he := ((h.small.level.sub_const D.threshold).abs.mul_const (C*K)).add
    (((h.scale.const_mul (K^2)).add hb).const_mul (D.threshold*C))
  have ht := he.add (h.small.beta.mul_const K)
  simp only [sub_self,abs_zero,zero_mul,mul_zero,add_zero] at ht
  refine ⟨_,ht,fun n => ?_⟩
  have ha := hA n
  rw [sub_neg_eq_add] at ha
  let F := (w n).d⁻¹ • Slope (w n).a
  let j := (exterior g).indicator (fun _ => (1:ℝ))
  filter_upwards [hw,ha,D.Y_bounded,(w n).A_sup,(w n).slope_sup,Lp.coeFn_sub F (w n).A,
    Lp.coeFn_add (w n).A D.Y,Lp.coeFn_sub (w n).freeLoad (-(D.threshold • D.mulN D.Y)),
    Lp.coeFn_sub ((w n).l • D.mulN F) ((w n).β • outside g (w n).A),
    Lp.coeFn_neg (D.threshold • D.mulN D.Y),Lp.coeFn_smul D.threshold (D.mulN D.Y),
    Lp.coeFn_smul (w n).l (D.mulN F),Lp.coeFn_smul (w n).β (outside g (w n).A),
    D.mulN_ae F,D.mulN_ae D.Y,outside_ae g (w n).A]
    with ξ hw ha hy hx hs hf hg h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  rw [hg,Pi.add_apply] at ha
  change |(F-(w n).A) ξ| ≤ _ at hs
  rw [hf,Pi.sub_apply] at hs
  have hp : |F ξ + D.Y ξ| ≤ K^2 * (w n).d + b n := by
    rw [show F ξ+D.Y ξ=F ξ-(w n).A ξ+((w n).A ξ+D.Y ξ) by ring]
    exact (abs_add_le _ _).trans (add_le_add hs ha)
  have hj : |j ξ| ≤ 1 := by
    by_cases hξ : ξ ∈ exterior g <;> simp [j,hξ]
  rw [h₁,Pi.sub_apply,Well.freeLoad,h₂,Pi.sub_apply,h₃,Pi.neg_apply,h₄,h₅,h₆,
    Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,h₇,h₈,h₉]
  change |(w n).l*(D.N ξ * F ξ) - (w n).β*(j ξ*(w n).A ξ) -
    -(D.threshold*(D.N ξ*D.Y ξ))| ≤ _
  rw [show (w n).l*(D.N ξ * F ξ) - (w n).β*(j ξ*(w n).A ξ) -
    -(D.threshold*(D.N ξ*D.Y ξ)) =
    -(((w n).l-D.threshold)*(D.N ξ*D.Y ξ)) +
    (w n).l*D.N ξ*(F ξ+D.Y ξ) - (w n).β*(j ξ*(w n).A ξ) by ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_neg,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw hy (abs_nonneg _) hC.le) (abs_nonneg _)
  · rw [abs_mul,abs_mul,abs_of_pos (w n).l_pos]
    exact mul_le_mul (mul_le_mul (w n).l_lt.le hw (abs_nonneg _) D.threshold_pos.le)
      hp (abs_nonneg _) (mul_pos D.threshold_pos hC).le
  · rw [abs_mul,abs_of_pos (w n).bp,abs_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hj).trans hx)
      (w n).bp.le

end Datum
end HeatSelection.Switch
