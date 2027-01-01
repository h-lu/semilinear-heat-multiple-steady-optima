module

public import HeatProof.SpatialControl

/-!
# Carleman inequality on the full strong space-time graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman
variable {α τ s T c M L : ℝ} {y v h : Path g} {hg : Allowed g}

theorem cut_zero {x : H g} (hz : cut (du_le_dx hg) x = 0) :
    ∀ᵐ ξ ∂dx g, ξ ∈ actuator g → x ξ = 0 := by
  rw [← ae_restrict_iff' (actuator_measurable g),actuator_restrict hg]
  have h₁ := cut_ae (du_le_dx hg) x
  rw [hz] at h₁
  exact h₁.symm.trans (Lp.coeFn_zero ℝ 2 (du g))

theorem weight_lower (hb : ∀ᵐ ξ ∂dx g, ξ ∉ actuator g → c*τ^2-M ≤ coeffV α τ ξ)
    {x : H g} (hz : cut (du_le_dx hg) x = 0) :
    (c*τ^2-M)*‖W g α τ x‖^2 ≤ ⟪W g α τ x,V g α τ (W g α τ x)⟫_ℝ := by
  let X := W g α τ x
  rw [norm_sq_L2,← integral_const_mul,L2.inner_def]
  refine integral_mono_ae ((norm_sq_integrable (Lp.memLp X)).const_mul _)
    (L2.integrable_inner _ _) ?_
  filter_upwards [W_ae g α τ x,V_ae g α τ X,cut_zero (hg := hg) hz,hb] with ξ h₁ h₂ h₃ h₄
  rw [Real.inner_apply,h₂,mul_left_comm _ (coeffV _ _ _) _,← sq,Real.norm_eq_abs,sq_abs]
  by_cases h : ξ ∈ actuator g
  · simp [h₁,h₃ h]
  exact mul_le_mul_of_nonneg_right (h₄ h) (sq_nonneg _)

theorem output_mem (hy : Derivatives s T y v h) (ht : s ≤ T) (α τ : ℝ) :
    MemLp (fun t => output g α τ (W g α τ (y t)) (v t) (h t)) 2 (dt s T) := by
  have hw := (W g α τ).comp_memLp' (dt_memLp (hy.primitive.continuous ht) 2)
  exact ((W g α τ).comp_memLp' (hy.1.sub hy.2.1)).add
    (((K g α).comp_memLp' hw).const_smul (3*τ))

theorem space_time (hg : Allowed g) (hα : 0 < α) (hτ : 0 ≤ τ)
    (hb : ∀ᵐ ξ ∂dx g, ξ ∉ actuator g → c*τ^2-M ≤ coeffV α τ ξ)
    (hy : Derivatives s T y v h) (ht : s ≤ T) (hs : y s = 0) (ht' : y T = 0)
    (hz : ∀ᵐ t ∂dt s T, cut (du_le_dx hg) (y t) = 0) :
    τ*(c*τ^2-M)*(∫ t, ‖W g α τ (y t)‖^2 ∂dt s T) ≤
      ∫ t, ‖output g α τ (W g α τ (y t)) (v t) (h t)‖^2 ∂dt s T := by
  let Y (t : ℝ) := W g α τ (y t)
  let Z (t : ℝ) := W g α τ (v t)
  let H₀ (t : ℝ) := A hg α τ (h t)
  have hw : Derivatives s T Y Z H₀ := weighted_time hg (weight_smooth g α τ) hy
  have h₁ : Y s = 0 := by simp [Y,hs]
  have h₂ : Y T = 0 := by simp [Y,ht']
  have hi := hw.orthogonal hg ht h₁ h₂
  have hj := hw.symmetric ht h₁ h₂ (D_ae g α).symm
  have hm := dt_memLp (hw.primitive.continuous ht) 2
  have h₃ := (norm_sq_integrable hm).const_mul (τ*(c*τ^2-M))
  have h₄ := (dt_inner_integrable hw.1 hw.2.1).const_mul 2
  have h₅ := (dt_inner_integrable hw.1 ((D g α).comp_memLp' hm)).const_mul (2*τ^2)
  have h₆ := norm_sq_integrable (output_mem hy ht α τ)
  have he := integral_mono_ae ((h₃.sub h₄).sub h₅) h₆ (by
    filter_upwards [hz,hy.2.2.2] with t hzero hd
    have hb' := mul_le_mul_of_nonneg_left (weight_lower (hg := hg) hb hzero) hτ
    have hp := spatial_full hg hα hτ hd (v t)
    simp only [inner_add_right,real_inner_smul_right] at hp
    simp only [Pi.sub_apply,Function.comp_apply,Y,Z,H₀]
    linarith only [hb',hp])
  rw [integral_sub' (h₃.sub h₄) h₅,integral_sub' h₃ h₄] at he
  simp only [Function.comp_apply,integral_const_mul,hi,hj,mul_zero,sub_zero] at he
  exact he

end Carleman
end HeatSelection
