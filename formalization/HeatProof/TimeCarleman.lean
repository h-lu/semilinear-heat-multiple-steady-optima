module

public import HeatProof.CrossTime

/-!
# A temporal Carleman estimate for either sign of the Laplacian
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s t T τ σ : ℝ} {c d e : ℝ → ℝ} {y v h : Path g}

theorem time_cross_le (c d e σ : ℝ) (y v h : H g) :
    let w := c • y
    let z := d • y
    let a := d • y + c • v
    let b := e • y + d • v
    (c*e-d^2)*‖y‖^2 + 2*σ*⟪a,c • h⟫_ℝ - (⟪w,b⟫_ℝ+⟪a,z⟫_ℝ) ≤
      c^2*‖v+σ • h‖^2 := by
  intro w z a b
  have hh := norm_add_sq_real a (σ • c • h-z)
  rw [show a+(σ • c • h-z) = c • (v+σ • h) by
    unfold a z;rw [smul_add,smul_comm σ c];abel,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inner_sub_right,real_inner_smul_right] at hh
  have he : ⟪w,b⟫_ℝ - ⟪a,z⟫_ℝ = (c*e-d^2)*‖y‖^2 := by
    simp only [w,b,a,z,inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_comm y v,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  linarith only [he,hh,sq_nonneg ‖a‖,sq_nonneg ‖σ • c • h-z‖]

theorem Derivatives.time_weight (hy : Derivatives s T y v h) (hg : Allowed g)
    (ht : s ≤ T) (h₀ : y s = 0) (h₁ : c T = 0) (σ : ℝ)
    (hd : ∀ t, HasDerivAt c (d t) t) (he : ∀ t, HasDerivAt d (e t) t)
    (hc : Continuous e) :
    (∫ t, (c t*e t-d t^2)*‖y t‖^2 ∂dt s T) ≤
      ∫ t, c t^2 * ‖v t + σ • h t‖^2 ∂dt s T := by
  have cc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have cd := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have hw := hy.mul ht cd hd
  have hz := hy.mul ht hc he
  have h₂ : c s • y s = 0 := by rw [h₀,smul_zero]
  have h₃ : c T • y T = 0 := by rw [h₁,zero_smul]
  have hv := hw.orthogonal hg ht h₂ h₃
  have hi := hw.primitive.inner_integral hz.primitive ht
  simp only [h₂,h₃,inner_zero_left,sub_self] at hi
  have h₄ : Integrable (fun t => (c t*e t-d t^2)*‖y t‖^2) (dt s T) :=
    (dt_memLp ((((cc.mul hc).sub (cd.pow 2)).continuousOn).mul
      ((hy.primitive.continuous ht).norm.pow 2)) 2).integrable (by norm_num)
  have h₅ := (dt_inner_integrable hw.1 hw.2.1).const_mul (2*σ)
  have h₆ := (dt_inner_integrable (dt_memLp (hw.primitive.continuous ht) 2) hz.1).add
    (dt_inner_integrable hw.1 (dt_memLp (hz.primitive.continuous ht) 2))
  have h₇ : Integrable (fun t => c t^2 * ‖v t + σ • h t‖^2) (dt s T) := by
    have hi' := norm_sq_integrable (time_smul cc (hy.1.add (hy.2.1.const_smul σ)))
    simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Pi.add_apply,Pi.smul_apply] using hi'
  have H := integral_mono ((h₄.add h₅).sub h₆) h₇ (fun t => time_cross_le _ _ _ _ _ _ _)
  rw [integral_sub' (h₄.add h₅) h₆,integral_add' h₄ h₅,integral_const_mul,hv] at H
  simp only [Pi.add_apply,hi,sub_zero,mul_zero,add_zero] at H
  exact H

end HeatSelection
