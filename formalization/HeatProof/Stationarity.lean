module

public import HeatProof.Descent

/-!
# Uniform gradient control by the total error and the exact minimum condition
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

variable {p q l w : Path g} {hp : Model P} {A N : ℝ}

theorem Model.gradient_bound (hp : Model P) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (ha : 0 ≤ A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y p q l : Path g},
      BoundedBy x R → Heat P T x u y → (∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) →
      (∀ r ∈ Icc 0 T, BoundedBy (y r) S) → Backward hp T y p q l →
      (∀ r ∈ Icc 0 T, BoundedBy (p r) A) →
      δ * (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) ≤ cost P T u y - value P T x := by
  let Z := stateCap g R (R*‖ones g‖) (2*M + A*‖ones g‖)
  obtain ⟨L,hL,hl⟩ := hp.taylor_bound (max S Z)
  let d := 1/(1+2*((P.β/2+A*L)/gap g^2))
  have hβ := hp.beta_pos
  have hg := gap_pos hp.geometry
  have h₁ : 0 < (P.β/2 + A*L)/gap g^2 := by positivity
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have he : -d + (1/2 + (P.β/2+A*L)/gap g^2)*d^2 = -d/2 := by
    unfold d
    generalize (P.β/2+A*L)/gap g^2 = B at h₁ ⊢
    field_simp
    ring
  refine ⟨d/2,half_pos hd,?_⟩
  intro T x u y p q l hx hy hu hs hb hA
  have hV := descend_mem hp.geometry hy.2.1 (hb.derivatives.primitive.continuous hy.1) d
  obtain ⟨z,hz,_⟩ := hp.heat_exists hy.1 x hV
  have hZ := hz.bounded hp hx.norm_le hx hR (descend_le hp.geometry hu hA ⟨hd.le,hd'⟩)
    (by positivity)
  have h := hb.descent hy hz hl hL ha hA (fun r hr => (hs r hr).mono (le_max_left _ _))
    (fun r hr => (hZ r hr).mono (le_max_right _ _))
  rw [he] at h
  linarith only [h,hz.value_le hp]

theorem Optimal.stationary (hy : Optimal P T x u y) (hb : Backward hp T y p q l)
    (hx : BoundedBy x R) (hR : 0 ≤ R)
    (hA : ∀ r ∈ Icc 0 T, BoundedBy (p r) A) (ha : 0 ≤ A) :
    ∀ᵐ r ∂dt 0 T, u r = -cut (du_le_dx hp.geometry) (p r) := by
  obtain ⟨M,hM,hm⟩ := hp.optimal_input_bound (R*‖ones g‖)
  have hu := hm hx.norm_le hy
  have hs := hy.1.bounded hp hx.norm_le hx hR hu hM
  obtain ⟨δ,hδ,h⟩ := hp.gradient_bound (S := stateCap g R (R*‖ones g‖) M) hR hM ha
  have hi := h hx hy.1 hu hs hb hA
  rw [hy.cost_eq,sub_self] at hi
  have hj := (mul_le_mul_iff_right₀ hδ).mp (hi.trans_eq (mul_zero δ).symm)
  have h0 := Eventually.of_forall (f := ae (dt 0 T))
    fun r => sq_nonneg ‖controlGradient hp.geometry u p r‖
  have he := (integral_eq_zero_iff_of_nonneg_ae h0 (norm_sq_integrable
    (gradient_mem hp.geometry hy.1.2.1 (hb.derivatives.primitive.continuous hy.1.1)))).mp
      (hj.antisymm (integral_nonneg_of_ae h0))
  filter_upwards [he] with r hr
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hr))

end HeatSelection
