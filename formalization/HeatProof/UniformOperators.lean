module

public import HeatProof.UniformScalars

/-!
# From a.e. uniform convergence to strong and operator norm limits
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


namespace Uniform
variable {X : ℕ → Space g → ℝ} {x : Space g → ℝ}

theorem field {X : ℕ → H g} {x : H g} {C : ℝ} (h : UniformH X x)
    (hc : 0 ≤ C) (hb : BoundedBy x C) :
    Uniform g (fun n => X n) x := by
  refine ⟨⟨C,hc,hb⟩,fun δ hd => ?_⟩
  filter_upwards [h.eventual hd] with n hn
  filter_upwards [hn,Lp.coeFn_sub (X n) x] with ξ hh he
  rwa [he,Pi.sub_apply] at hh

theorem strong {X : ℕ → H g} {x : H g} (h : Uniform g (fun n => X n) x) :
    Tendsto X atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε/(1+‖ones g‖)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h.2 _ hd] with n hn
  have hh : BoundedBy (X n-x) δ := by
    filter_upwards [hn,Lp.coeFn_sub (X n) x] with ξ hh ht
    rwa [ht,Pi.sub_apply]
  rw [dist_eq_norm]
  exact hh.norm_le.trans_lt ((mul_lt_mul_of_pos_left (lt_one_add ‖ones g‖) hd).trans_eq
    (div_mul_cancel₀ _ (by positivity)))

theorem op {A : ℕ → Op g} {a : Op g} (h : Uniform g X x)
    (ha : ∀ n, ActsAs (A n) (X n)) (hb : ActsAs a x) :
    Tendsto A atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.2 _ (half_pos he)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le ?_)
    (half_lt_self he)
  intro y
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ha n y,hb y,hn,Lp.coeFn_sub (A n y) (a y)] with ξ h₁ h₂ h₃ h₄
  rw [sub_apply,h₄,Pi.sub_apply,h₁,h₂,← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)

theorem at_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : Uniform g X 0) :
    Uniform g (fun n ξ => f (X n ξ)) (fun _ => f 0) := by
  refine ⟨⟨_,abs_nonneg _,Eventually.of_forall fun _ => le_rfl⟩,fun ε he => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hf ε he
  filter_upwards [h.2 _ (half_pos hδ)] with n hn
  filter_upwards [hn] with ξ ha
  rw [Pi.zero_apply,sub_zero] at ha
  rw [← Real.dist_eq]
  exact (hh (by rw [Real.dist_eq,sub_zero];exact ha.trans_lt (half_lt_self hδ))).le

end Uniform
end HeatSelection.Switch
