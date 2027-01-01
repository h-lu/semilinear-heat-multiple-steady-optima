module

public import HeatProof.CostSquare

/-!
# Integration of the principal and transverse bounds
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


theorem a_ae : ∀ᵐ ξ ∂dx g, w.a ξ = w.d * w.A ξ := by
  have hh := Lp.coeFn_smul w.d w.A
  conv at hh => lhs; rw [w.unscale_a]
  exact hh

theorem S_le : ∀ᵐ ξ ∂dx g, |w.S ξ| ≤ (w.A ξ)^2 := by
  filter_upwards [w.S_ae] with ξ he
  rw [he,abs_div,abs_of_nonneg (sq_nonneg _),abs_of_pos (add_pos (root_pos _) one_pos)]
  exact div_le_self (sq_nonneg _) (le_add_of_nonneg_left (root_pos _).le)

theorem off_ae (x : H g) : ∀ᵐ ξ ∂dx g, w.off x ξ = x ξ - w.coord x * w.A ξ := by
  filter_upwards [Lp.coeFn_sub x (w.coord x • w.A),Lp.coeFn_smul (w.coord x) w.A]
    with ξ h₁ h₂
  rw [off,h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul]

def fourth := w.l * D.moment w.S

end Datum.Well

namespace Datum.Bounds.Fits
variable {D : Datum g} {b : Bounds D} {w : D.Well} (h : b.Fits w)
include h

theorem integrate {x : H g} {j k l m t : ℝ}
    (he : ∀ᵐ ξ ∂dx g, j*w.density w.a ξ +
      k*(l*(w.n ξ*(w.S ξ)^2)-m*(w.A ξ)^2) - t*(w.off x ξ)^2 ≤ w.density x ξ) :
    k*(l*w.fourth-m*‖w.A‖^2) - t*‖w.off x‖^2 ≤ w.loss x := by
  have hi := (h.integrable w.a).const_mul j
  have hn := (L2.integrable_inner (𝕜 := ℝ) w.S (D.mulN w.S)).const_mul (l*w.l)
  have hm := (L2.integrable_inner (𝕜 := ℝ) w.A w.A).const_mul m
  have ht := (L2.integrable_inner (𝕜 := ℝ) (w.off x) (w.off x)).const_mul t
  have h₁ := (hn.sub' hm).const_mul k
  have h₂ := hi.add h₁
  simp only [Pi.add_def] at h₂
  have ht' := integral_mono_ae (h₂.sub' ht) (h.integrable x) (by
    filter_upwards [he,D.mulN_ae w.S] with ξ h₁ h₂
    simp only [Real.inner_apply,h₂]
    unfold Well.n at h₁
    linarith only [h₁])
  rw [integral_sub h₂ ht,integral_add hi h₁,integral_const_mul,integral_const_mul,
    integral_sub hn hm,integral_const_mul,integral_const_mul,integral_const_mul] at ht'
  have hh := h.tie
  rw [Well.loss] at hh
  rw [hh,← L2.inner_def,← L2.inner_def,← L2.inner_def,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at ht'
  unfold Well.fourth moment Well.loss
  linarith only [ht']

end Datum.Bounds.Fits
end HeatSelection.Switch
