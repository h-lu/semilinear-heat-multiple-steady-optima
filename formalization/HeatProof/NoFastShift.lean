module

public import HeatProof.IncrementDefect

/-!
# A uniform finite obstruction to fast decay for positive initial differences
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


variable {θ : ℝ}

theorem no_fast_shift (D : Datum g) (p : Mode g) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hθ : 0 < θ) :
    ∃ B : ℝ, 0 < B ∧ ForSmall (D := D) (fun w =>
      ∀ᶠ T in atTop, ∀ {z X Y}, w.Increment K T X Y →
        ones g ≤ (deltaPath z X Y 0).1 → BoundedBy (deltaPath z X Y 0).1 C →
        ∃ t ∈ Icc (0:ℝ) B, M*Real.exp (-θ*t) < ‖deltaPath z X Y t‖) := by
  obtain ⟨k,hk,hs,⟨m⟩⟩ := D.slow_negative hθ
  obtain ⟨s,hσ,hgain⟩ := supports_small m
  obtain ⟨a,ha,hl⟩ := localize D p K s hσ
  have h₀ := (one_pos.trans ha).le
  obtain ⟨d,c,t,hd,hc,ht,hh⟩ := m.window p hk hs h₀ M
  let A := earlyCap D p K
  let U := Variation.spatialSize D K C M
  have hA : 0 ≤ A := earlyCap_nn D p hK
  have hU : 0 ≤ U := Variation_size_nn D hK hC hM
  obtain ⟨b,⟨hb,ht',e,he,hb'⟩,hr⟩ := (hh.and (fast_terminal D hK hM hA hc hθ)).exists
  have hsmall : ForSmall (D := D) (fun w => defectSize w.ε A U ≤ e) := by
    refine forSmall fun W h => ?_
    have hj : Tendsto (fun n => (W n).ε) atTop (𝓝 0) := h.small
    have he' := (hj.mul_const (A+2)).mul_const U
    rw [zero_mul,zero_mul] at he'
    exact he'.eventually_le_const he
  obtain ⟨δ,hδ,hw⟩ := hgain.and (hl.and ((radius_small D).and hsmall))
  refine ⟨b+2,by linarith only [ha,hb],δ,hδ,?_⟩
  intro w hw'
  obtain ⟨hg,hloc,hR,he'⟩ := hw w hw'
  filter_upwards [eventually_ge_atTop (p.lag w+a+b+2)] with T hT z X Y i hinit hu
  have hu' : b+2 ≤ T := by linarith only [h₀,hT,p.lag_nn w]
  have hy (r) (hr : r ∈ Icc 0 (b+1)) : BoundedBy (Y r).2 A :=
    i.right.early i.slim hR hr.1 (by linarith only [hT,h₀,hr.2])
  have hy' := fun r (hs : r ∈ Icc 0 b) => hy r
    (Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hs)
  have hx (r) (hr : r ∈ Icc a b) : BoundedBy (X r).1 s ∧ BoundedBy (Y r).1 s := by
    have hv : r ∈ Icc a (T-p.lag w-a) := ⟨hr.1,by linarith only [hT,hr.2]⟩
    exact ⟨(hloc T X i.left r hv).2.1,(hloc T Y i.right r hv).2.1⟩
  by_contra! hn
  have hm (r) (hr : r ∈ Icc 0 (b+1)) : ‖deltaPath z X Y r‖ ≤ M :=
    (hn r ⟨hr.1,by linarith only [hr.2]⟩).trans (mul_le_of_le_one_right hM
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hr.1)))
  have hj (r) (hr : r ∈ Icc 0 b) := i.uniform (by linarith only [hu'] : b+1 ≤ T) hM hm hC hu hr
  have hq : b ≤ T := by linarith only [hu']
  have hr' := hr i hu' (fun r h => hn r ⟨by linarith only [ha,hb,h.1],h.2⟩)
    (fun r h => hy r ⟨h₀.trans (hb.trans h.1),h.2⟩)
  have hv := hb' (i.defect hq hA hy' hU hj he')
    (i.shifted hk hd h₀ hq hA hy' hU hj he' hg hx) hinit hr'
  exact hv.not_ge (hn t ⟨h₀.trans ht,by linarith only [ht']⟩)

end Datum.Well
end HeatSelection.Switch
