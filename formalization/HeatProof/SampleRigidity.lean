module

public import HeatProof.SampleEnds

/-!
# Exclusion of a nontrivial normalization at either end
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}

namespace Sample
variable (u : Sample m d a δ τ θ)

variable {U : ℕ → Sample m d a δ τ θ} {σ : ℕ → ℕ}


theorem threshold (b : Bounds D) (d : Decay D) (a τ : ℝ) (ht : δ < θ) :
    ∃ R : ℝ, 0 < R ∧ returnFactor d δ*armFactor b d δ a τ θ*Real.exp (-(θ-δ)*R) < 1 := by
  have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr ht))).const_mul
    (returnFactor d δ*armFactor b d δ a τ θ)
  rw [mul_zero] at hh
  simpa only [Function.comp_def,id,neg_mul] using
    ((eventually_gt_atTop 0).and (hh.eventually_lt_const one_pos)).exists

theorem drop (ht : ∀ᶠ n in atTop, t ∈ uIcc 0 (U n).s)
    (hj : Tendsto (fun n => (U n).J t) atTop (𝓝 0))
    (hr : returnFactor d δ*armFactor b d δ a τ θ*Real.exp (-(θ-δ)*|t|) < 1) :
    ∀ᶠ n in atTop, ‖(U n).Z 0‖ < 1 := by
  have hh := (hj.norm.const_mul (returnFactor d δ*Real.exp (δ*|t|))).add_const
    (returnFactor d δ*armFactor b d δ a τ θ*Real.exp (-(θ-δ)*|t|))
  rw [norm_zero,mul_zero,zero_add] at hh
  filter_upwards [ht,hh.eventually_lt_const hr] with n hn he
  exact ((U n).recover hn).trans_lt he

theorem initial_impossible (hs : Tendsto (fun n => (U n).s) atTop atTop)
    (hw : Small (fun n => (U n).w)) (hl : ∀ n, (U n).Starts K L)
    (hb : Mild U) (hK : 0 ≤ K) (hL : 0 ≤ L) (ht : δ < θ)
    (hx : Tendsto (fun n => ((U n).start L 0).1) atTop (𝓝 0)) : False := by
  obtain ⟨j⟩ := current D hK
  obtain ⟨M,hm⟩ := initial_variation hs hw hl hb hL
  obtain ⟨R,hr,hq⟩ := threshold b d a τ ht
  rw [← abs_of_pos hr] at hq
  have hc := hm.initial j hx (add_nonneg hL hr.le)
  have hd : Tendsto (fun n => (U n).J R) atTop (𝓝 0) := by
    simpa only [start,add_sub_cancel_left,Pi.zero_apply] using
      hc.tendsto_at (right_mem_Icc.mpr (add_nonneg hL hr.le))
  have he : ∀ᶠ n in atTop, R ∈ uIcc 0 (U n).s := by
    filter_upwards [hs.eventually (eventually_ge_atTop R)] with n hn
    rw [uIcc_of_le (hr.le.trans hn)]
    exact ⟨hr.le,hn⟩
  obtain ⟨n,hn,hf⟩ := ((drop he hd hq).and
    (Metric.tendstoUniformlyOn_iff.mp hc 1 one_pos)).exists
  rcases (hl n).norm with ⟨r,h',he'⟩|he'
  · have hu := hf r ⟨h'.1,h'.2.trans (le_add_of_nonneg_right hr.le)⟩
    rw [Pi.zero_apply,dist_zero_left,he'] at hu
    exact (lt_irrefl _ hu)
  exact hn.ne he'

theorem final_impossible (hs : Tendsto (fun n => (U n).s) atTop atBot)
    (hw : Small (fun n => (U n).w)) (hl : ∀ n, (U n).Ends K L p)
    (hb : Mild U) (hK : 0 ≤ K) (hL : 0 ≤ L) (ht : δ < θ)
    (hf : ∀ R η : ℝ, 0 < η → ∃ s ≤ R, ∀ᶠ n in atTop, ‖(U n).Z s‖ ≤ η) : False := by
  obtain ⟨j⟩ := current D hK
  obtain ⟨⟨M,hm⟩,he⟩ := final_variation hs hw hl hb hL
  obtain ⟨R,hr,hq⟩ := threshold b d a τ ht
  have hh := neg_nonpos.mpr hr.le
  have hc := hm.remote j he hL (transfer_past hs hf) hh
  have hd : Tendsto (fun n => (U n).J (-R)) atTop (𝓝 0) :=
    hc.tendsto_at (left_mem_Icc.mpr hh)
  have hk : ∀ᶠ n in atTop, -R ∈ uIcc 0 (U n).s := by
    filter_upwards [hs.eventually (eventually_le_atBot (-R))] with n hn
    rw [uIcc_of_ge (hn.trans hh)]
    exact ⟨hn,hh⟩
  have hv : Tendsto (fun n => (U n).J 0) atTop (𝓝 0) :=
    hc.tendsto_at (right_mem_Icc.mpr hh)
  have hn := hv.norm
  rw [norm_zero] at hn
  obtain ⟨n,hn',hl'⟩ := ((drop hk hd (by rwa [abs_neg,abs_of_pos hr])).and
    (hn.eventually_lt_const one_pos)).exists
  exact (hl n).norm.elim hl'.ne hn'.ne

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
