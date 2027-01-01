module

public import HeatProof.EnergyVisit

/-!
# Vanishing central energy as the horizon grows, uniformly for each fixed tuning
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


theorem interior_energy (hv : h.Visible) (hτ : 0 < τ) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {T L U : ℝ} {X : ℝ → E g},
      w.Best K T X → h.Strip τ L U X → 0 ≤ L → U ≤ T → M ≤ U-L →
      ∀ t ∈ Icc L U, |h.energy (h.spine X L U t)| < η := by
  obtain ⟨ρ,hρ,he⟩ := h.near_energy hη
  let ε := D.spread/6*ρ/2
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
  intro T L U X hx i hl hu hM t ht
  obtain ⟨r,hr,j,hj⟩ := hv' hx (L+N) (by linarith only [hl,hN]) (by linarith only [hN,hu,hM])
  have hr' : r ∈ Icc L U := ⟨by linarith only [hr.1,hN],by linarith only [hr.2,hM,hN]⟩
  have hc : N ≤ clearance L U r := le_min (by linarith only [hr.1]) (by linarith only [hr.2,hM])
  rw [i.leg.conserve ht hr']
  apply he _ j
  apply lt_of_mul_lt_mul_left _ (div_nonneg hp.le (by norm_num) : 0 ≤ D.spread/6)
  have hh : C*Real.exp (-τ*clearance L U r) ≤ ε :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr hτ.le))) hi.le).trans hn
  exact (i.visit_close hv hr' j).trans_lt ((add_lt_add_of_le_of_lt hh hj).trans_eq
    (show ε+ε = _ by unfold ε;ring))

open PrincipalHeat

def late (p : Mode g) (w : D.Well) (L T : ℝ) := T-p.lag w-L

theorem energy_eventually (hv : h.Visible) (hτ : 0 < τ)
    (p : Mode g) (K : ℝ) (hL : 0 ≤ L) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ X : ℝ → E g, w.Best K T X → h.Strip τ L (late p w L T) X →
      ∀ t ∈ Icc L (late p w L T), |h.energy (h.spine X L (late p w L T) t)| < η := by
  obtain ⟨M,_,hm⟩ := h.interior_energy hv hτ K hη
  filter_upwards [eventually_ge_atTop (M+p.lag w+2*L)] with T ht X hx hi
  exact hm hx hi hL (by unfold late;linarith only [p.lag_nn w,hL])
    (by unfold late;linarith only [ht])

end Datum.Bounds.Patch
end HeatSelection.Switch
