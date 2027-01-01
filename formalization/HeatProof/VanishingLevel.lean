module

public import HeatProof.LeadingLimit

/-!
# Nonzero tied states coalesce with zero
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


theorem shape_even (x : H g) : Shape (-x) = Shape x := by
  apply Lp.ext
  filter_upwards [Shape_ae (-x),Shape_ae x,Lp.coeFn_neg x] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃,Pi.neg_apply,shape,shape,root,root,neg_sq]

theorem shape_near_positive (D : Datum g) (hd : 0 < d) :
    0 < D.moment (Shape (d • D.Y)) := by
  have h : ∀ᵐ ξ ∂dx g, 0 < Shape (d • D.Y) ξ := by
    filter_upwards [D.Y_pos,Shape_ae (d • D.Y),Lp.coeFn_smul d D.Y] with ξ hp he ha
    rw [he,ha,Pi.smul_apply,smul_eq_mul]
    exact shape_pos (mul_pos hd hp).ne'
  exact D.weighted_pos h h

theorem Small.vanish (hs : Small w) (hu : D.Principal u)
    (ha : Tendsto (fun n => (w n).A) atTop (𝓝 (transfer D.hg u)))
    (hd : Tendsto (fun n => (w n).d) atTop (𝓝 d)) : d = 0 := by
  have hh := (hd.smul ha).congr fun n => (w n).unscale_a
  have he := (hs.level.mul ((D.cont_readout.tendsto _).comp hh))
  have hi := le_of_tendsto_of_tendsto' (hd.pow 2) he (fun n => by
    simp only [Function.comp_apply,← (w n).tie]
    exact le_add_of_nonneg_right (mul_nonneg (w n).bp.le (sq_nonneg _)))
  rw [D.readout_eq,D.moment_smul] at hi
  have hn := ge_of_tendsto hd (Eventually.of_forall fun n => (w n).d_pos.le)
  by_contra hne
  have hp := D.shape_near_positive (lt_of_le_of_ne hn (Ne.symm hne))
  have ht : 0 < D.moment (Shape (d • transfer D.hg u)) := by
    rcases D.orientation hu with h|h
    · rw [h]
      exact hp
    rw [h,map_neg,smul_neg,shape_even]
    exact hp
  linarith only [hi,mul_pos D.threshold_pos ht,congrArg (d^2 * ·) hu.2]

structure AxisLimit (w : ℕ → D.Well) (u : U g) : Prop where
  small : Small w
  principal : D.Principal u
  ctrl : Tendsto (fun n => (w n).u) atTop (𝓝 u)
  state : Tendsto (fun n => (w n).A) atTop (𝓝 (transfer D.hg u))
  scale : Tendsto (fun n => (w n).d) atTop (𝓝 0)

theorem Small.axis_limit (hs : Small w) :
    ∃ u : U g, ∃ σ : ℕ → ℕ, StrictMono σ ∧ AxisLimit (w ∘ σ) u := by
  obtain ⟨u,σ,hσ,hu,hc,ha⟩ := hs.unit_subseq
  obtain ⟨d,_,τ,hτ,hd⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (w (σ n)).d)
    (fun n => ⟨(w (σ n)).d_pos.le,(w (σ n)).d_bound⟩)
  have h := hs.subseq (hσ.comp hτ)
  have h₁ := ha.comp hτ.tendsto_atTop
  have hz := h.vanish hu h₁ hd
  exact ⟨u,_,hσ.comp hτ,h,hu,hc.comp hτ.tendsto_atTop,h₁,hz ▸ hd⟩

end Datum
end HeatSelection.Switch
