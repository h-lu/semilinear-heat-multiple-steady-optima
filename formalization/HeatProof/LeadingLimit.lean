module

public import HeatProof.UnitWell

/-!
# Identification of the leading direction along arbitrary sequences of ties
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


def Small (w : ℕ → D.Well) := Tendsto (fun n => (w n).ε) atTop (𝓝 0)

theorem Small.subseq (hs : Small w) (hσ : StrictMono σ) : Small (w ∘ σ) :=
  (show Tendsto (fun n => (w n).ε) atTop (𝓝 0) from hs).comp hσ.tendsto_atTop

theorem Small.beta (hs : Small w) : Tendsto (fun n => (w n).β) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := hs
  exact squeeze_zero (fun n => (w n).bp.le) (fun n => (w n).range.strict.le)
    (by simpa using (h.pow 2).const_mul D.drop.choose)

theorem Small.level (hs : Small w) : Tendsto (fun n => (w n).l) atTop (𝓝 D.threshold) := by
  let C := D.threshold*(2*‖bump D.test‖*size g)
  let K := D.threshold * loss g ‖D.mulN‖ * C / D.gain
  have h : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := hs
  have hl := (h.mul_const K).const_sub D.threshold
  rw [zero_mul,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_
    (fun n => (w n).l_lt.le)
  intro n
  have hg := D.gain_pos
  have hk := size_pos D.hg
  have hn : 0 ≤ loss g ‖D.mulN‖ := by unfold loss; positivity
  have h₁ := mul_le_mul (w n).l_lt.le (w n).d_bound (w n).d_pos.le D.threshold_pos.le
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (w n).ep.le hn)
  have ht : D.threshold * D.gain = 1 := inv_mul_cancel₀ hg.ne'
  dsimp only [K]
  rw [← mul_div_assoc,sub_div' hg.ne',div_le_iff₀ hg]
  unfold C
  linarith only [ht,h₂,(w n).sandwich]

theorem Small.unit_limit (hs : Small w)
    (ht : Tendsto (fun n => transfer D.hg (w n).u) atTop (𝓝 (transfer D.hg u))) :
    Tendsto (fun n => (w n).A) atTop (𝓝 (transfer D.hg u)) := by
  have h : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := hs
  have hh := squeeze_zero_norm (fun n => (w n).close)
    (by simpa only [zero_mul] using h.mul_const (size g))
  simpa only [sub_add_cancel,zero_add] using hh.add ht

theorem Small.unit_subseq (hs : Small w) :
    ∃ u : U g, ∃ σ : ℕ → ℕ, StrictMono σ ∧ D.Principal u ∧
      Tendsto (fun n => (w (σ n)).u) atTop (𝓝 u) ∧
      Tendsto (fun n => (w (σ n)).A) atTop (𝓝 (transfer D.hg u)) := by
  obtain ⟨u,σ,hσ,hu,ht⟩ := transfer_compact D.hg (fun n => (w n).u_norm.le)
  have ha := (hs.subseq hσ).unit_limit ht
  have h₁ := ge_of_tendsto (((D.cont_moment.tendsto _).comp ha).const_mul D.threshold)
    (Eventually.of_forall fun n => (w (σ n)).near_axis)
  have h₂ := hu.norm_le (R := 1) (Eventually.of_forall fun n => (w (σ n)).u_norm.le)
  have h₃ := D.base_le u
  have hn : ‖u‖ = 1 := h₂.antisymm (by nlinarith only [h₁,h₃,norm_nonneg u])
  refine ⟨u,σ,hσ,⟨hn,h₁.antisymm' (by rw [hn,one_pow] at h₃;exact h₃)⟩,?_,ha⟩
  apply (hu.quadratic (tendsto_const_nhds (x := (0:ℝ)))
    (m := 1^2/2+0) (tendsto_const_nhds.congr fun n => by simp [Well.u_norm])).2
  rw [hn]

end Datum
end HeatSelection.Switch
