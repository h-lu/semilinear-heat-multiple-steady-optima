module

public import HeatProof.Multiply

/-!
# The two bounded coefficients at an actual steady triple
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}

structure Linearized (P : Problem g) (a p : H g) where
  Q : H g →L[ℝ] H g
  M : H g →L[ℝ] H g
  potential : ActsAs Q (fun ξ => deriv P.f (a ξ))
  weight : ActsAs M (multiplier P a p)

theorem BoundedBy.linearized (ha : BoundedBy a R) (hp : Model P)
    (hb : BoundedBy p A) : Nonempty (Linearized P a p) := by
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  have hQ₁ : AEStronglyMeasurable (fun ξ => deriv P.f (a ξ)) (dx g) :=
    (hp.smooth.continuous_deriv (by norm_num)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable a)
  have hQ₂ : ∀ᵐ ξ ∂dx g, |deriv P.f (a ξ)| ≤ K := by
    filter_upwards [ha] with ξ h
    rw [← hQ _ h,abs_of_nonneg (Q.bounds _).1]
    exact (Q.bounds _).2
  obtain ⟨L,hL⟩ := multiply_exists hQ₁ hQ₂
  have hf : ContDiff ℝ 2 (deriv P.f) := hp.smooth.deriv' (n := 2)
  have hc := hf.continuous_deriv (by norm_num)
  have h₁ : AEStronglyMeasurable (multiplier P a p) (dx g) :=
    (aestronglyMeasurable_const.indicator (exterior_measurable g)).sub
      ((hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a)).mul
        (Lp.aestronglyMeasurable p))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hc.continuousOn
  have h₂ : ∀ᵐ ξ ∂dx g, |multiplier P a p ξ| ≤ P.β + D*A := by
    filter_upwards [ha,hb] with ξ hx hy
    have h : |(exterior g).indicator (fun _ => P.β) ξ| ≤ P.β := by
      by_cases hi : ξ ∈ exterior g
      · rw [indicator_of_mem hi,abs_of_pos hp.beta_pos]
      rw [indicator_of_notMem hi,abs_zero];exact hp.beta_pos.le
    refine (abs_sub _ _).trans (add_le_add h ?_)
    rw [abs_mul]
    have hd := hD _ (abs_le.mp hx)
    exact mul_le_mul hd hy (abs_nonneg _) ((norm_nonneg _).trans hd)
  obtain ⟨M,hM⟩ := multiply_exists h₁ h₂
  exact ⟨L,M,hL,hM⟩

theorem Triple.linearized (ht : Triple P a u p) (hp : Model P) :
    Nonempty (Linearized P a p) := by
  obtain ⟨_,_,hb⟩ := ht.2.1.bounded hp
  exact (ht.1.1.bound hp le_rfl).linearized hp hb

namespace Linearized
variable (D : Linearized P a p)

theorem potential_eq (hp : Model P) (ha : BoundedBy a R) :
    ∃ (K : ℝ) (Q : Coefficient K), ∀ x, D.Q x = Q.act a x := by
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  refine ⟨K,Q,fun x => Lp.ext ?_⟩
  filter_upwards [ha,D.potential x,Q.act_ae a x] with ξ h₁ h₂ h₃
  rw [h₂,h₃,hQ _ h₁]

theorem positive (hp : Model P) (x : H g) : 0 ≤ ⟪x,D.Q x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [D.potential x] with ξ h
  rw [Pi.zero_apply,Real.inner_apply,h]
  have hh : 0 ≤ deriv P.f (a ξ) := hp.mono.deriv_nonneg
  linarith only [mul_nonneg hh (sq_nonneg (x ξ))]

end Linearized

end HeatSelection
