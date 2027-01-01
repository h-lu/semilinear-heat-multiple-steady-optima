module

public import HeatProof.CutSettings

/-!
# Simultaneous bounds with the radius chosen before the tuned parameters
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
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}


namespace Settings
variable {b : Bounds D} {d : Decay D} {δ a τ θ η : ℝ}

structure Domain (m : Margin b) (d : Decay D) (a δ τ θ η : ℝ) (w : D.Well) : Prop where
  h : Patch m w d a δ
  flat : h.Flat η
  vis : h.Visible
  read : h.Readable
  track : h.planeLift.Tracks τ
  rates : h.Rates τ θ

theorem domain_lim (m : Margin b) (d : Decay D) (hd : 0 < δ)
    (hs : 40*δ ≤ θ) (hf : 2*θ ≤ τ) (ht : τ ≤ d.k) :
    ∃ η a : ℝ, 0 < a ∧ opening m η (b.radius d δ a) ≤ min (1/4) (θ/100) ∧
      ForSmall (Domain m d a δ τ θ η) := by
  have hh : 0 < θ := by linarith only [hd,hs]
  have hτ : 0 < τ := by linarith only [hf,hh]
  have hk : 2*δ ≤ d.k := by linarith only [hs,hf,ht,hd]
  have hm : 0 < min ((1:ℝ)/4) (θ/100) / 2 := by positivity
  have h₁ : Tendsto (fun z : ℝ => 36*z*ratio m) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using (hi.const_mul 36).mul_const (ratio m)
  obtain ⟨η,hη,hv⟩ := ((flat_lim m d hd hk).and (h₁.eventually_le_const hm)).exists
  have h₂ := ((D.radius_lim.div_const (widthFactor b d δ)).const_mul 3).mul_const (ratio m)
  rw [zero_div,mul_zero,zero_mul] at h₂
  have h₃ : ∀ᶠ z in D.localizing, 0 < z.1 ∧
      opening m η (b.radius d δ z.1) ≤ min (1/4) (θ/100) ∧ Domain m d z.1 δ τ θ η z.2 := by
    filter_upwards [D.radius_pos,hη,h₂.eventually_le_const hm,visible_lim m d δ,
      readable_lim m d δ,tracking_lim d δ hτ ht,
      rates_lim (τ := τ) m d δ hh (by linarith only [hh,hf,ht]) (by linarith only [hs,hf,hd])]
      with z ha hz ho hvis hr htr hrates
    obtain ⟨h,hu⟩ := hz
    refine ⟨ha,?_,h,hu,hvis h,hr h,htr h.fit,hrates h⟩
    unfold opening Bounds.radius
    linarith only [hv,ho]
  obtain ⟨a,e,he,h⟩ := (nest.mp h₃).exists
  have h₄ : ∃ w : D.Well, w.ε < e := by
    let ε := min 1 (e/2)
    have hp : 0 < ε := lt_min one_pos (half_pos he)
    have hu := D.cap_pos hp
    have hr : D.Range ε (D.betaCap ε/2) :=
      ⟨hp,min_le_left _ _,half_pos hu,half_lt_self hu⟩
    exact ⟨hr.well.choose,hr.well.choose_spec.1.trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self he))⟩
  obtain ⟨w,hw⟩ := h₄
  exact ⟨η,a,(h _ hw).1,(h _ hw).2.1,e,he,fun _ hu => (h _ hu).2.2⟩

end Settings

end Datum
end HeatSelection.Switch
