module

public import HeatProof.ModulusSystem

/-!
# Interior estimates uniform in the temporal frequency
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {X Y V W S D J Q : ℝ → ℝ}

theorem primitive_step (hu : Primitive 0 l u v)
    (h₀ : 0 ≤ u t) (h : 0 ≤ t) (ht : t+d ≤ l) (hd : 0 < d)
    (hv : ∀ x ∈ Icc t (t+d), M ≤ v x) : M ≤ u (t+d)/d := by
  have ht' := le_add_of_nonneg_right (a := t) hd.le
  have he := hu.restrict h ht
  have hi := integral_mono_ae (integrable_const M) he.1 ((dt_ae_closed _ _).mono hv)
  rw [he.change ht',integral_const,dt_univ ht',smul_eq_mul,add_sub_cancel_left] at hi
  rw [le_div_iff₀ hd]
  linarith only [hi,h₀]

theorem ModulusSystem.step (he : ModulusSystem l ν Q u S D J)
    (ht : 0 ≤ t) (hd : 0 < d) (hl : t+d ≤ l) :
    S t ≤ u (t+d)/d ∧ D t ≤ S (t+d)/d ∧ J t ≤ D (t+d)/d ∧
    ν^2*u t ≤ J (t+d)/d := by
  have hl' : 0 ≤ l := by linarith
  have hs : t+d ≤ l := by linarith
  obtain ⟨hu,hS,hD,hJ⟩ := he.order hl'
  have h₁ (x) (hx : x ∈ Icc 0 l) := he.flat.ge.trans (hS (left_mem_Icc.mpr hl') hx hx.1)
  have h₂ (x) (hx : x ∈ Icc 0 l) := he.start.ge.trans (hJ (left_mem_Icc.mpr hl') hx hx.1)
  have hi : t ∈ Icc 0 l := ⟨ht,by linarith⟩
  have hsub := Icc_subset_Icc ht hs
  refine ⟨primitive_step he.amp (he.norm _ hi) ht hs hd ?_,
    primitive_step he.slope (h₁ _ hi) ht hs hd ?_,primitive_step he.speed (he.sq _ hi) ht hs hd ?_,
    primitive_step he.area (h₂ _ hi) ht hs hd ?_⟩
  · intro x hx
    linarith only [hS hi (hsub hx) hx.1,h₁ x (hsub hx)]
  · intro x hx
    exact (hD hi (hsub hx) hx.1).trans (le_add_of_nonneg_right
      (mul_nonneg (he.positive _ (hsub hx)) (he.norm _ (hsub hx))))
  · intro x hx
    linarith only [hJ hi (hsub hx) hx.1,h₂ _ (hsub hx),
      mul_nonneg (he.positive _ (hsub hx)) (h₁ x (hsub hx))]
  intro x hx
  exact mul_le_mul_of_nonneg_left (hu hi (hsub hx) hx.1) (sq_nonneg _)

theorem ModulusSystem.smaller (he : ModulusSystem (2*d) ν Q u S D J)
    (hd : 0 < d) (h : ∀ t ∈ Icc 0 (2*d), u t ≤ M) (ht : t ∈ Icc 0 d) :
    D t ≤ M/(d/4)^2 ∧ ν^2*u t ≤ M/(d/4)^4 := by
  let k := d/4
  have hk : 0 < k := by unfold k;positivity
  have hs (x) (hx : 0 ≤ x) (hx' : x+k ≤ 2*d) := he.step hx hk (by linarith)
  have h0 := hs t ht.1 (by unfold k;linarith only [ht.2,hd])
  have h1 := hs (t+k) (add_nonneg ht.1 hk.le) (by unfold k;linarith only [ht.2,hd])
  have h2 := hs (t+k+k) (by linarith [ht.1]) (by unfold k;linarith only [ht.2,hd])
  have h3 := hs (t+k+k+k) (by linarith [ht.1]) (by unfold k;linarith only [ht.2,hd])
  have hi := h (t+k+k+k+k) ⟨by linarith [ht.1],by unfold k;linarith only [ht.2,hd]⟩
  have hj := h (t+k+k) ⟨by linarith [ht.1],by unfold k;linarith only [ht.2,hd]⟩
  have step {x y z : ℝ} (hx : x ≤ y/k) (hy : y ≤ z) : x ≤ z/k :=
    hx.trans (div_le_div_of_nonneg_right hy hk.le)
  constructor
  · exact (step h0.2.1 (step h1.1 hj)).trans_eq (by unfold k;ring)
  exact (step h0.2.2.2 (step h1.2.2.1 (step h2.2.1 (step h3.1 hi)))).trans_eq
    (by unfold k;ring)

end HeatSelection.Cubic
