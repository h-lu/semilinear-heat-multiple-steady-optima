module

public import HeatProof.ReverseCompact

/-!
# The adjoint equation on an initial portion, with no terminal condition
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

def LocalAdjoint (P : Problem g) (T : ℝ) (y p : Path g) : Prop :=
  ∃ q l : Path g, Derivatives 0 T p q l ∧
    ∀ᵐ r ∂dt 0 T, ∀ᵐ ξ ∂dx g,
      -q r ξ - l r ξ + deriv P.f (y r ξ) * p r ξ = source P (y r) ξ

theorem LocalAdjoint.continuous (h : LocalAdjoint P T y p) (ht : 0 ≤ T) :
    ContinuousOn p (Icc 0 T) := by
  obtain ⟨q,l,hd,_⟩ := h
  exact hd.primitive.continuous ht

theorem LocalAdjoint.restrict (h : LocalAdjoint P T y p) (ht : t ≤ T)
    (he : EqOn y z (Icc 0 t)) : LocalAdjoint P t z p := by
  obtain ⟨q,l,hd,hh⟩ := h
  refine ⟨q,l,hd.restrict le_rfl ht,?_⟩
  filter_upwards [ae_mono (dt_mono le_rfl ht) hh,dt_ae_closed 0 t] with r hr hr'
  rwa [← he hr']

def adjointForce (hp : Model P) (Q : Coefficient K) (y p : Path g) : Path g :=
  fun r => sourceField hp (y r) - Q.act (y r) (p r)

theorem adjointForce_ae (hp : Model P) {Q : Coefficient K}
    (hQ : ∀ r : ℝ, |r| ≤ S → Q.val r = deriv P.f r)
    {r : ℝ} (hr : BoundedBy (y r) S) :
    ∀ᵐ ξ ∂dx g, adjointForce hp Q y p r ξ =
      source P (y r) ξ - deriv P.f (y r ξ) * p r ξ := by
  filter_upwards [Lp.coeFn_sub (sourceField hp (y r)) (Q.act (y r) (p r)),
    sourceField_ae hp (y r),Q.act_ae (y r) (p r),hr] with ξ h₁ h₂ h₃ h₄
  rw [adjointForce,h₁,Pi.sub_apply,h₂,h₃,hQ _ h₄]

theorem LocalAdjoint.linear (h : LocalAdjoint P T y p) (hp : Model P) {Q : Coefficient K}
    (hQ : ∀ r : ℝ, |r| ≤ S → Q.val r = deriv P.f r)
    (hy : ∀ r ∈ Icc 0 T, BoundedBy (y r) S) (ht : 0 ≤ T) :
    LinearHeat T (p T) (backwards T (adjointForce hp Q y p)) (backwards T p) := by
  obtain ⟨q,l,hd,hh⟩ := h
  have he : -q-l =ᵐ[dt 0 T] adjointForce hp Q y p := by
    filter_upwards [hh,dt_ae_closed 0 T] with r hr hr'
    apply Lp.ext
    filter_upwards [hr,Lp.coeFn_sub (-q r) (l r),Lp.coeFn_neg (q r),
      adjointForce_ae (p := p) hp hQ (hy r hr')] with ξ h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply,Pi.neg_apply,h₂,h₃,h₄,← h₁,add_sub_cancel_right]
  have h₁ := hd.reverse_full.linear ht
  rw [backwards_start] at h₁
  have h₂ : -backwards T q - backwards T l =ᵐ[dt 0 T] backwards T (adjointForce hp Q y p) :=
    (backwards_whole T).quasiMeasurePreserving.ae he
  refine ⟨ht,h₁.forcing.ae_eq h₂,h₁.continuous,h₁.initial,fun s hs hs' => ?_⟩
  obtain ⟨v,w,hv,hw⟩ := h₁.strong s hs hs'
  refine ⟨v,w,hv,?_⟩
  filter_upwards [hw,ae_mono (dt_mono hs.le (le_refl T)) h₂] with r hr he'
  rw [hr,he']

theorem localAdjoint_of_linear {f : Path g} (hp : Model P) {Q : Coefficient K}
    (hQ : ∀ r : ℝ, |r| ≤ S → Q.val r = deriv P.f r)
    (hy : ∀ r ∈ Icc 0 T, BoundedBy (y r) S)
    (h : LinearHeat T x f (backwards T p))
    (he : ∀ᵐ r ∂dt 0 T, f (T-r) = adjointForce hp Q y p r)
    (ht : 0 < t) (ht' : t < T) : LocalAdjoint P t y p := by
  obtain ⟨v,l,hv,hl⟩ := h.backward le_rfl ht ht'
  rw [backwards_invol] at hv
  refine ⟨v,l,hv,?_⟩
  filter_upwards [hl,ae_mono (dt_mono le_rfl ht'.le) he,dt_ae_closed 0 t] with r h₁ h₂ hr
  rw [h₂] at h₁
  filter_upwards [adjointForce_ae (p := p) hp hQ (hy r ⟨hr.1,hr.2.trans ht'.le⟩),
    Lp.coeFn_neg (l r + adjointForce hp Q y p r),
    Lp.coeFn_add (l r) (adjointForce hp Q y p r)] with ξ h₃ h₄ h₅
  rw [h₁,h₄,Pi.neg_apply,neg_neg,h₅,Pi.add_apply,h₃]
  abel

end HeatSelection
