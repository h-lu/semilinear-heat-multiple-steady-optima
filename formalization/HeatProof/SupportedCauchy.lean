module

public import HeatProof.SupportedMotion

/-!
# Uniqueness from the actual initial state and initial price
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
variable {D : Datum g} {w : D.Well} {A R S T K : ℝ} {x : H g} {u v : Input g}
    {y z p q : Path g} {W : H g → ℝ}


theorem local_unique (hy : Heat w.task T x u y) (hz : Heat w.task T x v z)
    (hp : LocalAdjoint w.task T y p) (hq : LocalAdjoint w.task T z q)
    (hu : ∀ᵐ r ∂dt 0 T, u r = -cut (du_le_dx D.hg) (p r))
    (hv : ∀ᵐ r ∂dt 0 T, v r = -cut (du_le_dx D.hg) (q r))
    (ha : ∀ r ∈ Icc 0 T, BoundedBy (y r) R) (hb : ∀ r ∈ Icc 0 T, BoundedBy (z r) R)
    (hc : ∀ r ∈ Icc 0 T, BoundedBy (q r) A) (ht : 0 < T) (h₀ : p 0 = q 0) :
    ∀ r ∈ Icc 0 T, y r = z r ∧ p r = q r := by
  have h := (local_state hy hp hu).sub (local_state hz hq hv)
  rw [sub_self] at h
  obtain ⟨a,l,hd,he⟩ := h.zero_strong D.hg
  obtain ⟨b,j,hb',h'⟩ := hp
  obtain ⟨c,k,hc',h''⟩ := hq
  obtain ⟨B,hB⟩ := w.model.reaction_lipschitz R
  obtain ⟨C,K,hC⟩ := w.model.adjoint_lipschitz R A
  have hm : PairForces 0 T (y-z) (p-q) a (b-c) l (j-k) (2*(B^2+C^2+K^2+1)) := by
    filter_upwards [he,h',h'',dt_ae_closed 0 T] with r h₁ h₂ h₃ hr
    have hi := hC (ha r hr) (hb r hr) (hc r hr) h₂ h₃
    have hf := pow_le_pow_left₀ (norm_nonneg _)
      (hB (ha r hr) (hb r hr) (w.reaction_eq _) (w.reaction_eq _)) 2
    rw [mul_pow] at hf
    have hj : a r-l r = -feedbackMap D.hg (p r-q r)-(w.reaction (y r)-w.reaction (z r)) := by
      rw [h₁,Pi.sub_apply,law,law,map_sub]
      abel
    have hg := sub_norm_sq (-feedbackMap D.hg (p r-q r)) (w.reaction (y r)-w.reaction (z r))
    rw [norm_neg] at hg
    simp only [pairSq,Pi.sub_apply,hj]
    have hn := sq_nonneg ‖y r-z r‖
    have hn' := sq_nonneg ‖p r-q r‖
    linarith only [hi,hf,hg,pow_le_pow_left₀ (norm_nonneg _)
      (feedbackMap_bound D.hg (p r-q r)) 2,hn,mul_nonneg (sq_nonneg K) hn,
      mul_nonneg (sq_nonneg B) hn',mul_nonneg (sq_nonneg C) hn']
  have hi := hm.initial D.hg hd (hb'.sub hc') ht h.initial (sub_eq_zero.mpr h₀)
  exact fun r hr => ⟨sub_eq_zero.mp (hi r hr).1,sub_eq_zero.mp (hi r hr).2⟩

end Datum.Well
end HeatSelection.Switch
