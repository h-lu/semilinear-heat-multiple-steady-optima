module

public import HeatProof.PinIntegral

/-!
# Exponential smallness of the integrated state and adjoint on moving unit windows
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}

theorem inv_shell_int {E : ℝ → ℝ} (he : ContinuousOn E (Icc s T)) (μ : ℝ) :
    Integrable (fun t => (shell μ s T t)⁻¹^2 * E t) (dt s T) :=
  weighted_int he ((shell_cont _ _ _).inv₀ (fun t => (shell_pos _ _ _ t).ne'))

theorem LineEstimate.inv_shell (hb : LineEstimate hg D σ C) (hC : 0 < C)
    (hμ : 0 < μ) (h₀ : 12*C*μ^2 ≤ 1)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (ht : s ≤ T)
    (hr : smallResidual hg D σ μ s T x p v q h l)
    (hE : ∀ t ∈ Icc s T, pairSq (x t) (p t) ≤ R) (hR : 0 ≤ R) :
    (∫ t, (shell μ s T t)⁻¹^2 * pairSq (x t) (p t) ∂dt s T) ≤ 40*R/μ := by
  have he := pairSq_cont (hx.primitive.continuous ht) (hp.primitive.continuous ht)
  have hi := (weighted_int he (pin_cont μ s T)).const_mul 2
  have hi' := (weighted_int he (shell_cont μ s T)).const_mul 2
  have hh := integral_mono (inv_shell_int he μ) (hi.add hi')
    (fun t => (mul_le_mul_of_nonneg_right (pin_inv μ s T t)
      (pairSq_nonneg (x t) (p t))).trans_eq (by simp only [Pi.add_apply];ring))
  simp only [Pi.add_apply,integral_add hi hi',integral_const_mul] at hh
  rw [show 40*R/μ = 10*(2*R*(2/μ)) by ring]
  linarith only [hh,hb.pin hC hμ h₀ hx hp ht hr,shell_weighted he hE hR hμ ht]

theorem local_mass {E : ℝ → ℝ} (he : ContinuousOn E (Icc s T)) (hn : ∀ t, 0 ≤ E t)
    (hμ : 0 < μ) (hh : (∫ r, (shell μ s T r)⁻¹^2 * E r ∂dt s T) ≤ K)
    (hs : s ≤ t-1) (ht : t+1 ≤ T) :
    (∫ r, E r ∂dt (t-1) (t+1)) ≤ (Real.exp μ * shell μ s T t)^2 * K := by
  have hi := inv_shell_int he μ
  have hi' := hi.mono_measure (dt_mono hs ht)
  have h₁ := (integral_mono_measure (dt_mono hs ht)
    (Eventually.of_forall fun r => mul_nonneg (sq_nonneg _) (hn r)) hi).trans hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  rw [← integral_const_mul]
  have hm := (dt_memLp he 2).integrable (by norm_num)
  refine integral_mono_ae (hm.mono_measure (dt_mono hs ht)) (hi'.const_mul _) ?_
  filter_upwards [dt_ae_closed (t-1) (t+1)] with r hr
  have h₂ : shell μ s T r ≤ Real.exp μ * shell μ s T t := by
    simpa only [mul_one] using shell_move hμ.le
      (abs_le.mpr (show -1 ≤ r-t ∧ r-t ≤ 1 from ⟨by linarith [hr.1],by linarith [hr.2]⟩)) s T
  have hs' := shell_pos μ s T r
  calc
    E r = shell μ s T r ^ 2 * ((shell μ s T r)⁻¹^2 * E r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs'.le h₂ 2)
      (mul_nonneg (sq_nonneg _) (hn _))

end HeatSelection
