module

public import HeatProof.PointResidual

/-!
# Exact deviation equations along a bounded optimality system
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

/-- The two equations with feedback on a positive-time subinterval. -/
structure Motion (hp : Model P) (s T : ℝ) (y p : Path g) : Prop where
  forward : ∃ v h F : Path g, Derivatives s T y v h ∧
    ∀ᵐ r ∂dt s T, Reaction P (y r) (F r) ∧
      v r - h r + F r = -feedbackMap hp.geometry (p r)
  backward : ∃ q l : Path g, Derivatives s T p q l ∧
    ∀ᵐ r ∂dt s T, ∀ᵐ ξ ∂dx g,
      -q r ξ - l r ξ + deriv P.f (y r ξ) * p r ξ = source P (y r) ξ

theorem System.motion (h : System hp T x u y p S) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Motion hp s t y p := by
  obtain ⟨v,l,F,hd,_,he⟩ := h.state.balance hp.geometry hs hst ht
  obtain ⟨q,w,hw⟩ := h.backward
  refine ⟨⟨v,l,F,hd,?_⟩,q,w,hw.derivatives.restrict hs.le ht,
    ae_mono (dt_mono hs.le ht) hw.equation⟩
  filter_upwards [he,ae_mono (dt_mono hs.le ht) h.input] with r hr hh
  exact ⟨hr.1,by rw [hr.2,force,hh,map_neg,feedbackMap_apply]⟩

def disp (y : Path g) (a : H g) : Path g := fun t => y t - a

theorem Motion.residual (hm : Motion hp s T y p) (ht : Triple P a c b)
    (D : Linearized P a b) :
    ∃ v q h l : Path g, Derivatives s T (disp y a) v h ∧ Derivatives s T (disp p b) q l ∧
      ∀ᵐ t ∂dt s T,
        (∀ᵐ ξ ∂dx g, forwardR hp.geometry D 0 (y t-a) (p t-b) (v t) (h t) ξ =
          -rem₁ P.f (a ξ) (y t ξ)) ∧
        (∀ᵐ ξ ∂dx g, backwardR D 0 (y t-a) (p t-b) (q t) (l t) ξ =
          -rem₂ P.f (a ξ) (y t ξ) (b ξ) (p t ξ)) := by
  obtain ⟨v,h,F,hv,he⟩ := hm.forward
  obtain ⟨q,l,hq,hh⟩ := hm.backward
  obtain ⟨z,J,hz,hj,ha⟩ := (steady_iff_drift hp.geometry).mp ht.1.1
  obtain ⟨w,hw,hb⟩ := ht.2.1
  rw [ht.feedback hp,map_neg,← feedbackMap_apply] at ha
  have h₁ := hv.sub (hz.frozen s T)
  have h₂ := hq.sub (hw.frozen s T)
  rw [sub_zero] at h₁ h₂
  refine ⟨_,_,_,_,h₁,h₂,?_⟩
  filter_upwards [he,hh] with r hr hr'
  exact ⟨forwardR_ae D hr.1 hj hr.2 ha.symm,backwardR_ae D hr' hb⟩

theorem Triple.linearize (ht : Triple P a c b) (hp : Model P) (D : Linearized P a b)
    (R : ℝ) (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃s T : ℝ⦄ ⦃y p : Path g⦄,
      Motion hp s T y p → (∀ t ∈ Icc s T, BoundedBy (y t) R) →
      (∀ t ∈ Icc s T, BoundedBy (y t-a) δ) →
      ∃ v q h l : Path g, Derivatives s T (disp y a) v h ∧ Derivatives s T (disp p b) q l ∧
        smallResidual hp.geometry D 0 μ s T (disp y a) (disp p b) v q h l := by
  have ha := ht.1.1.bound hp le_rfl
  obtain ⟨A,hA,hb⟩ := ht.2.1.bounded hp
  obtain ⟨δ,hδ,h⟩ := hp.relative (max (smoothSize g (‖c‖/gap g) ‖c‖) R) hA hμ
  refine ⟨δ,hδ,?_⟩
  intro s T y p hm hy hs
  obtain ⟨v,q,l,w,hv,hq,he⟩ := hm.residual ht D
  refine ⟨_,_,_,_,hv,hq,?_⟩
  filter_upwards [he,dt_ae_closed s T] with t hr h'
  exact h (ha.mono (le_max_left _ _)) ((hy _ h').mono (le_max_right _ _)) hb (hs _ h')
    hr.1 hr.2

end HeatSelection
