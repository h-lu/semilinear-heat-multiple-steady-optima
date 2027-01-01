module

public import HeatProof.UniformFields

/-!
# Closure of both normalized quadratic signals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


theorem Principal.values {D : Datum g} (hp : D.Principal u) :
    ∀ᵐ ξ ∂dx g, |transfer D.hg u ξ| ≤ size g ∧ (transfer D.hg u ξ)^2/2 = D.Y₂ ξ := by
  have h : ∀ᵐ ξ ∂dx g, |transfer D.hg u ξ| = |D.Y ξ| := by
    rcases D.orientation hp with hu|hu
    · rw [hu]
      exact Eventually.of_forall fun _ => rfl
    rw [hu,map_neg]
    filter_upwards [Lp.coeFn_neg D.Y] with ξ he
    change |(-D.Y) ξ| = _
    rw [he,Pi.neg_apply,abs_neg]
  filter_upwards [h,D.Y_bounded,D.Y₂_ae] with ξ he hb h₂
  rw [he,← sq_abs,he,sq_abs,h₂]
  exact ⟨hb,rfl⟩

theorem Well.S_bound (w : D.Well) : BoundedBy w.S ((size g)^2) := by
  filter_upwards [w.S_ae,w.A_sup] with ξ he ha
  rw [he,abs_div,abs_of_nonneg (sq_nonneg _),abs_of_pos (add_pos (root_pos _) one_pos)]
  exact (div_le_self (sq_nonneg _) (by linarith [root_pos (w.a ξ)])).trans
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha _)

theorem AxisLimit.second (h : AxisLimit w u) : UniformH (fun n => (w n).S) D.Y₂ := by
  obtain ⟨c,hc,hb⟩ := h.uniform_state
  let K := size g
  have ht := ((hc.mul_const (K+K)).add ((h.scale.const_mul K).const_mul (K^2))).div_const 2
  simp only [zero_mul,mul_zero,add_zero,zero_div] at ht
  refine ⟨_,ht,fun n => ?_⟩
  filter_upwards [(w n).S_ae,(w n).S_bound,(w n).bounded,(w n).A_sup,
    h.principal.values,hb n,Lp.coeFn_sub (w n).A (transfer D.hg u),Lp.coeFn_sub (w n).S D.Y₂]
    with ξ hs ht ha hu hv hd h₁ h₂
  rw [h₁,Pi.sub_apply] at hd
  rw [h₂,Pi.sub_apply,← hv.2,le_div_iff₀' two_pos,← abs_of_pos (by norm_num : (0:ℝ)<2),
    ← abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he : (w n).S ξ * (root ((w n).a ξ) + 1) = ((w n).A ξ)^2 := by
    rw [hs,div_mul_cancel₀ _ (add_pos (root_pos _) one_pos).ne']
  rw [show 2*((w n).S ξ-(transfer D.hg u ξ)^2/2) =
    ((w n).A ξ-transfer D.hg u ξ)*((w n).A ξ+transfer D.hg u ξ) -
      (w n).S ξ*shape ((w n).a ξ) by unfold shape; linarith only [he]]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hu hv.1))
    (abs_nonneg _) ((abs_nonneg _).trans hd))
    (mul_le_mul ht ((abs_of_nonneg (shape_nonneg _)).le.trans ((shape_le _).trans ha))
      (abs_nonneg _) (sq_nonneg _))

theorem AxisLimit.core (h : AxisLimit w u) : UniformH (fun n => (w n).J) D.Y₂ := by
  obtain ⟨c,hc,hb⟩ := h.second
  let K := size g
  have ht := ((h.scale.const_mul K).const_mul (K^2)).add hc
  simp only [mul_zero,add_zero] at ht
  refine ⟨_,ht,fun n => ?_⟩
  filter_upwards [(w n).J_ae,(w n).S_bound,(w n).bounded,hb n,
    Lp.coeFn_sub (w n).J D.Y₂,Lp.coeFn_sub (w n).S D.Y₂] with ξ hj hs ha hh h₁ h₂
  rw [h₁,Pi.sub_apply,← sub_add_sub_cancel _ ((w n).S ξ)]
  rw [h₂,Pi.sub_apply] at hh
  refine (abs_add_le _ _).trans (add_le_add ?_ hh)
  have hi : (w n).J ξ * root ((w n).a ξ) = (w n).S ξ :=
    (eq_div_iff (root_pos _).ne').mp hj
  have he : |(w n).J ξ| ≤ K^2 := by
    rw [hj,abs_div,abs_of_pos (root_pos _)]
    exact (div_le_self (abs_nonneg _) (root_ge _)).trans hs
  rw [show (w n).J ξ-(w n).S ξ = -((w n).J ξ * shape ((w n).a ξ)) by
    unfold shape;linarith only [hi],abs_neg,abs_mul]
  exact mul_le_mul he ((abs_of_nonneg (shape_nonneg _)).le.trans ((shape_le _).trans ha))
    (abs_nonneg _) (sq_nonneg _)

end Datum
end HeatSelection.Switch
