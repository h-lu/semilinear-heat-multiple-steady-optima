module

public import HeatProof.CriticalRatio

/-!
# Attainment and separation from the zero response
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
variable (D : Datum g)


variable {D} {y : H g} {u : U g}

theorem Range.nonzero (h : D.Range ε β) (hs : D.Static ε y u) (hp : 0 < D.readout y) :
    u ≠ 0 := by
  intro hu
  have he := D.readout_bound h.modulus hs
  rw [hu,norm_zero,mul_zero] at he
  exact hp.not_ge he

theorem Range.tied (h : D.Range ε β) :
    ∃ a b, D.Static ε a b ∧ b ≠ 0 ∧
      ‖b‖^2 + β*‖observe g a‖^2 = D.level ε β * D.readout a := by
  obtain ⟨l,hl,_⟩ := h.competitor
  obtain ⟨L,_,hL,hq⟩ := exists_seq_tendsto_sInf (show (D.quotients ε β).Nonempty from
    ⟨l,hl⟩) h.bdd
  change Tendsto L atTop (𝓝 (D.level ε β)) at hL
  obtain ⟨C,hC⟩ := hL.bddAbove_range
  have hpos (i : ℕ) := h.below (hq i)
  choose Y U hs hp he using hq
  have hb (i : ℕ) : ‖U i‖ ≤ C*(2*‖bump D.test‖*size g) := by
    have hk := size_pos D.hg
    exact (h.control_bound (hs i) (he i).le (hpos i).le).trans
      (mul_le_mul_of_nonneg_right (hC (mem_range_self i)) (by positivity))
  obtain ⟨a,b,σ,hσ,ha,hw,hs'⟩ := Steady.subseq (D.static_model h.modulus) hs hb
  have ht := hL.comp hσ.tendsto_atTop
  have hr := (D.cont_readout.tendsto _).comp ha
  have hc := ((((observe g).continuous.tendsto _).comp ha).norm.pow 2).const_mul β
  have hj := (ht.mul hr).div_const 2
  have hh := hw.quadratic (hc.div_const 2) (hj.congr' (by
    refine Eventually.of_forall fun n => ?_
    simp only [Function.comp_apply,← he]
    ring))
  have hlower := h.lower hs'
  have hte : ‖b‖^2 + β*‖observe g a‖^2 = D.level ε β * D.readout a :=
    by linarith only [hh.1,hlower]
  refine ⟨a,b,hs',?_,hte⟩
  intro hz
  have hu := (hh.2 (by linarith only [hte])).norm
  rw [hz,norm_zero] at hu
  have hv := ht.mul ((hu.const_mul (ε * loss g ‖D.mulN‖)).const_add D.gain)
  rw [mul_zero,add_zero] at hv
  have hge := ge_of_tendsto hv (Eventually.of_forall fun i =>
    h.separate (hs (σ i)) (he _).le (hpos _).le (h.nonzero (hs _) (hp _)))
  have hlt := mul_lt_mul_of_pos_right h.level_lt D.gain_pos
  rw [threshold,inv_mul_cancel₀ D.gain_pos.ne'] at hlt
  exact hlt.not_ge hge

theorem Range.level_pos (h : D.Range ε β) : 0 < D.level ε β := by
  obtain ⟨a,b,_,hb,he⟩ := h.tied
  have h₁ := norm_pos_iff.mpr hb
  have h₂ := h.bp
  exact pos_of_mul_pos_left (he ▸ (show 0 < ‖b‖^2 + β*‖observe g a‖^2 by positivity))
    (D.readout_nn _)

end Datum
end HeatSelection.Switch
