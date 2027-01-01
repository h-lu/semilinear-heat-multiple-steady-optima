module

public import HeatProof.FeedbackLimit

/-!
# Determination of the costate on a shared positive history
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

theorem LocalAdjoint.unique (hp : Model P) (h : LocalAdjoint P T y p)
    (h' : LocalAdjoint P T y q) (ht : 0 < T)
    (hy : ∀ r ∈ Icc 0 T, BoundedBy (y r) R)
    (hc : ∀ᵐ r ∂dt 0 T, cut (du_le_dx hp.geometry) (p r) =
      cut (du_le_dx hp.geometry) (q r)) : EqOn p q (Icc 0 T) := by
  obtain ⟨K,Q,hQ⟩ := hp.coefficient R
  obtain ⟨v,l,hv,he⟩ := h
  obtain ⟨w,j,hw,he'⟩ := h'
  suffices hh : EqOn (p-q) 0 (Icc 0 T) from fun r hr => sub_eq_zero.mp (hh hr)
  apply Carleman.backward_zero (L := K) hp.geometry (hv.sub hw) ht
  · filter_upwards [hc] with r hr
    rw [Pi.sub_apply,map_sub,hr,sub_self]
  filter_upwards [he,he',dt_ae_closed 0 T] with r h₁ h₂ hr
  simp only [Pi.sub_apply]
  filter_upwards [h₁,h₂,hy r hr,Lp.coeFn_sub (-(v r-w r)) (l r-j r),
    Lp.coeFn_neg (v r-w r),Lp.coeFn_sub (v r) (w r),Lp.coeFn_sub (l r) (j r),
    Lp.coeFn_sub (p r) (q r)] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have h₉ := Q.bounds (y r ξ)
  rw [hQ _ h₃] at h₉
  simp only [h₄,h₅,h₆,h₇,h₈,Pi.sub_apply,Pi.neg_apply]
  rw [show -(v r ξ-w r ξ)-(l r ξ-j r ξ) =
      -(deriv P.f (y r ξ)*(p r ξ-q r ξ)) by linarith only [h₁,h₂],
    abs_neg,abs_mul,abs_of_nonneg h₉.1]
  exact mul_le_mul_of_nonneg_right h₉.2 (abs_nonneg _)

theorem LocalAdjoint.motion (h : LocalAdjoint P T y p) (hp : Model P)
    (hy : Heat P T x u y)
    (hu : ∀ᵐ r ∂dt 0 T, u r = -cut (du_le_dx hp.geometry) (p r))
    (hs : 0 < s) (hst : s < T) : Motion hp s T y p := by
  obtain ⟨v,l,F,hd,_,he⟩ := hy.balance hp.geometry hs hst le_rfl
  obtain ⟨q,w,hw,hq⟩ := h
  refine ⟨⟨v,l,F,hd,?_⟩,q,w,hw.restrict hs.le le_rfl,ae_mono (dt_mono hs.le le_rfl) hq⟩
  filter_upwards [he,ae_mono (dt_mono hs.le (le_refl T)) hu] with r hr hh
  exact ⟨hr.1,by rw [hr.2,force,hh,map_neg,feedbackMap_apply]⟩

end HeatSelection
