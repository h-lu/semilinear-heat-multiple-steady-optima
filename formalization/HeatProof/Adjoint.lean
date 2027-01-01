module

public import HeatProof.ObsForce

/-!
# Backward equation with zero terminal condition on bounded states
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

/-- The stronger version keeps the two derivatives for estimates. -/
structure Backward (hp : Model P) (T : ℝ) (y p v h : Path g) : Prop where
  terminal : p T = 0
  derivatives : Derivatives 0 T p v h
  equation : ∀ᵐ t ∂dt 0 T, ∀ᵐ ξ ∂dx g,
    -v t ξ - h t ξ + deriv P.f (y t ξ) * p t ξ = source P (y t) ξ

theorem Backward.adjoint {hp : Model P} (hb : Backward hp T y p v h)
    (ht : 0 ≤ T) : Adjoint P T y p :=
  ⟨hb.derivatives.primitive.continuous ht,hb.terminal,v,h,hb.derivatives,hb.equation⟩

theorem Model.backward (hp : Model P) (R : ℝ) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
    ∀ {T : ℝ} {y : Path g}, 0 ≤ T → ContinuousOn y (Icc 0 T) →
      (∀ r ∈ Icc 0 T, BoundedBy (y r) R) →
        ∃ p v h, Backward hp T y p v h ∧
          (∀ r ∈ Icc 0 T, BoundedBy (p r) A) ∧ (∫ r, ‖v r‖^2 ∂dt 0 T) ≤ M*T := by
  obtain ⟨C,hC,hb⟩ := hp.source_bound R
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  refine ⟨C*g.R^2,(C*‖ones g‖+K*(C*g.R^2*‖ones g‖))^2,
    mul_nonneg hC (sq_nonneg _),sq_nonneg _,?_⟩
  intro T y ht hy hR
  have hr {r : ℝ} (h : r ∈ Icc 0 T) : T-r ∈ Icc 0 T := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  let W := sourceField hp ∘ backwards T y
  have hw : ContinuousOn W (Icc 0 T) :=
    (sourceField_cont hp).comp_continuousOn (backwards_cont hy)
  obtain ⟨p,v,h,h₀,hd,he,ha,hm⟩ := Q.solve_bounded hp.geometry ht (backwards_cont hy) hw hC
    ((dt_ae_closed 0 T).mono fun _ h => hb _ (hR _ (hr h)))
  refine ⟨backwards T p,-backwards T v,backwards T h,
    ⟨by simp only [backwards,sub_self,h₀],hd.reverse_full,?_⟩,
    fun _ h => ha _ (hr h),?_⟩
  · filter_upwards [(backwards_whole T).quasiMeasurePreserving.ae he,
      dt_ae_closed 0 T] with r h₁ h₂
    change v (T-r) - h (T-r) + Q.act (y (T-(T-r))) (p (T-r)) =
      sourceField hp (y (T-(T-r))) at h₁
    rw [sub_sub_cancel] at h₁
    have h₃ := sourceField_ae hp (y r)
    rw [← h₁] at h₃
    filter_upwards [h₃,Lp.coeFn_add (v (T-r)-h (T-r)) (Q.act (y r) (p (T-r))),
      Lp.coeFn_sub (v (T-r)) (h (T-r)),Lp.coeFn_neg (v (T-r)),
      Q.act_ae (y r) (p (T-r)), hR r h₂] with ξ hw h₄ h₅ h₆ h₇ hx
    simp only [backwards,Pi.neg_apply,h₆,neg_neg]
    simpa only [h₄,Pi.add_apply,h₅,Pi.sub_apply,h₇,hQ _ hx] using hw
  simp only [backwards,Pi.neg_apply,norm_neg]
  rwa [(backwards_whole T).integral_comp (MeasurableEquiv.subLeft T).measurableEmbedding
    (fun r => ‖v r‖^2)]

end HeatSelection
