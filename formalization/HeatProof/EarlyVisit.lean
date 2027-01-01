module

public import HeatProof.Rightward

/-!
# A visit to one of the two wells before any prescribed late cut
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}


theorem early_visit (hv : h.Visible) (hτ : 0 < τ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ {T L U r : ℝ} {X : ℝ → E g},
      w.Best K T X → h.Strip τ L U X → 0 ≤ L → U ≤ T → L+M ≤ r → r ≤ U →
      ∃ t ∈ Icc L r, (h.spine X L U t).1 < c := by
  let ε := D.spread/6*c/2
  have hp := D.spread_pos
  have hd : 0 < ε := by unfold ε; positivity
  obtain ⟨B,hB,hv'⟩ := w.visit K h.valid hd
  let C := Sheet.trackingFactor d τ*innerSize b d δ a τ
  have hi : 0 < C := mul_pos (Sheet.tracking_pos d hτ) (inner_pos _ _ _ h.fit.positive hτ)
  have ht : Tendsto (fun s : ℝ => C*Real.exp (-τ*s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id,← neg_mul,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hτ)).const_mul C
  obtain ⟨N,hN,hn⟩ := ((eventually_ge_atTop 1).and (ht.eventually_le_const hd)).exists
  refine ⟨2*N+B,by linarith only [hB,hN],?_⟩
  intro T L U r X hx i hl hu hM hr
  obtain ⟨t,ht,j,hj⟩ := hv' hx (L+N) (by linarith only [hl,hN]) (by linarith only [hN,hu,hM,hr])
  have ht' : t ∈ Icc L r := ⟨by linarith only [ht.1,hN],by linarith only [ht.2,hM,hN]⟩
  have hq : N ≤ clearance L U t :=
    le_min (by linarith only [ht.1]) (by linarith only [ht.2,hM,hr])
  have hh : C*Real.exp (-τ*clearance L U t) ≤ ε :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr hτ.le))) hi.le).trans hn
  have hu := (i.visit_close hv (Icc_subset_Icc_right hr ht') j).trans_lt
    ((add_lt_add_of_le_of_lt hh hj).trans_eq
      (show ε+ε = D.spread/6*c by unfold ε;ring))
  have hw : ‖(h.spine X L U t).1-w.location j‖ < c := (norm_fst_le _).trans_lt
    ((mul_lt_mul_iff_right₀ (div_pos hp (by norm_num : (0:ℝ)<6))).mp hu)
  rw [Real.norm_eq_abs] at hw
  have he : w.location j ≤ 0 := by cases j <;> simp [Well.location,w.d_pos.le]
  exact ⟨t,ht',by linarith only [(abs_lt.mp hw).2,he]⟩

end Datum.Bounds.Patch
end HeatSelection.Switch
