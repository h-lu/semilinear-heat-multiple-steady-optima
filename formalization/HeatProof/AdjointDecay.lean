module

public import HeatProof.NearIntegral

/-!
# Decay of the backward equation on a segment close to one steady state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

theorem Model.adjoint_energy (hp : Model P) (R : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃x a p b v l w : H g⦄,
      BoundedBy x R → BoundedBy a R → BoundedBy b A →
      (∀ᵐ ξ ∂dx g, -v ξ - l ξ + deriv P.f (x ξ) * p ξ = source P x ξ) →
      (∀ᵐ ξ ∂dx g, -w ξ + deriv P.f (a ξ) * b ξ = source P a ξ) →
      Dirichlet (p-b) (l-w) →
      gap g*‖p-b‖^2 + ⟪p-b,-v⟫_ℝ ≤ ‖p-b‖ * (C * ‖x-a‖) := by
  have hs : ContDiff ℝ 2 (deriv P.f) := hp.smooth.deriv' (n := 2)
  obtain ⟨L,hL⟩ := hs.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (-R) R) isCompact_Icc
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  let C := P.β + L*A
  refine ⟨C,add_nonneg hp.beta_pos.le (mul_nonneg L.coe_nonneg hA),?_⟩
  intro x a p b v l w hx ha hb he he' hd
  have hf : ‖-v-(l-w)+Q.act x (p-b)‖ ≤ C*‖x-a‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hx,ha,hb,he,he',Lp.coeFn_sub x a,Lp.coeFn_sub p b,
      Lp.coeFn_sub (-v) (l-w),Lp.coeFn_neg v,Lp.coeFn_sub l w,Q.act_ae x (p-b),
      Lp.coeFn_add (-v-(l-w)) (Q.act x (p-b))] with ξ hx ha hb he he' h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have h₈ := hL.dist_le_mul _ (abs_le.mp hx) _ (abs_le.mp ha)
    rw [Real.dist_eq,Real.dist_eq] at h₈
    have h₉ : |(exterior g).indicator (fun _ => P.β) ξ| ≤ P.β := by
      by_cases hi : ξ ∈ exterior g <;> simp [hi,abs_of_pos hp.beta_pos,hp.beta_pos.le]
    simp only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Real.norm_eq_abs,
      hQ _ hx]
    rw [show -v ξ-(l ξ-w ξ)+deriv P.f (x ξ)*(p ξ-b ξ) =
      (source P x ξ - source P a ξ) - (deriv P.f (x ξ)-deriv P.f (a ξ))*b ξ
      by linarith only [he,he'],source_diff]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right h₉ (abs_nonneg _))
      (mul_le_mul h₈ hb (abs_nonneg _) (mul_nonneg L.coe_nonneg (abs_nonneg _)))).trans_eq ?_
    unfold C
    ring
  have hi := (real_inner_le_norm (p-b) _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  rw [inner_add_right,inner_sub_right] at hi
  linarith only [hi,hd.energy hp.geometry,Q.act_nonneg x (p-b)]

theorem Primitive.reverse_decay {M : ℝ} (ht : s ≤ t) (hg : Allowed g)
    (hy : Primitive s t y v)
    (he : ∀ᵐ r ∂dt s t, gap g*‖y r‖^2+⟪y r,-v r⟫_ℝ ≤ ‖y r‖*M) :
    ‖y s‖^2 ≤ Real.exp (-(gap g)*(t-s))*‖y t‖^2 + M^2/gap g^2 := by
  have hk := gap_pos hg
  have h : Primitive 0 (t-s) (backwards t y) (-(backwards t v)) :=
    Primitive.reverse (by simpa using hy)
  have hh : ∀ᵐ r ∂dt 0 (t-s), gap g*‖y (t-r)‖^2+⟪y (t-r),-v (t-r)⟫_ℝ ≤ ‖y (t-r)‖*M :=
    (backwards_dt t 0 (t-s)).quasiMeasurePreserving.ae (by simpa only [sub_sub_cancel,sub_zero] using he)
  have hw := h.weighted_bound (k := gap g) (sub_nonneg.mpr ht) (integrable_const (M^2/gap g))
    (hh.mono fun r hr => young_sq _ _ _ _ hk hr)
  rw [growth_integral hk (sub_nonneg.mpr ht)] at hw
  simp only [backwards,sub_sub_cancel,sub_zero,mul_zero,Real.exp_zero,one_mul] at hw
  apply le_of_mul_le_mul_left _ (Real.exp_pos (gap g*(t-s)))
  rw [mul_add,← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul]
  linarith only [hw,show 0 ≤ M^2/gap g^2 by positivity]

end HeatSelection
