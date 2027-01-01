module

public import HeatProof.CutDomain

/-!
# Uniform choices for all minimizers from the initial ball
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


theorem exists_settings (D : Datum g) (hK : 0 ≤ K) :
    ∃ P : Settings D K, ForSmall P.Prepared := by
  obtain ⟨b⟩ := D.bounds
  obtain ⟨m⟩ := b.margin
  obtain ⟨d⟩ := decay_exists D
  obtain ⟨p⟩ := exists_mode D.hg
  let τ := d.k/2
  let θ := τ/2
  let δ := θ/100
  have hτ : 0 < τ := half_pos d.pos
  have hθ : 0 < θ := half_pos hτ
  have hδ : 0 < δ := by unfold δ;positivity
  have hs : 40*δ ≤ θ := by unfold δ;linarith
  have hf : 2*θ ≤ τ := by unfold θ;linarith
  have ht : τ ≤ d.k := (half_lt_self d.pos).le
  have hd : δ < θ := by linarith only [hs,hδ]
  have hk : 2*δ ≤ d.k := by linarith only [hd,hf,ht]
  obtain ⟨η,a,ha,hslope,hdom⟩ := Settings.domain_lim m d hδ hs hf ht
  obtain ⟨L,hu,hcover⟩ := cover b d δ ha hτ p K
  have hL := (one_pos.trans hu).le
  obtain ⟨out,ho,hout⟩ := outgoing_small m d a δ p K hτ hL
  obtain ⟨len,c,hℓ,hc,hangle⟩ := angle_small m d a τ hK hL hd
  obtain ⟨R,ξ,hR,_,hn⟩ := narrow_small m d hδ hk ha hc
  let B := min out ((R/2)/(2*ratio m))
  have hB : 0 < B := by have := ratio_pos m; unfold B; positivity
  have hp := half_pos (pace_pos m hB)
  obtain ⟨first,e,h₁,he,hi⟩ := regular_entry_small m d a τ hK hL hd hp
  obtain ⟨last,f,h₂,hf',hj⟩ := regular_exit_small m d a τ p hK hL hd hp
  have hsize : ForSmall (D := D) (fun w => w.d ≤ B/2) :=
    forSmall fun _ h => h.scale.eventually_le_const (half_pos hB)
  refine ⟨⟨b,m,d,p,a,δ,τ,θ,η,L,out,c,R,ξ,B,len,first,last,e,f,hK,ha,hδ,hτ,hs,hf,hu,
    ho,hc,hR,hB,min_le_left _ _,min_le_right _ _,hℓ,h₁,h₂,he,hf',hslope⟩,?_⟩
  obtain ⟨r,hr,h⟩ := hdom.and (hcover.and (hout.and (hangle.and (hn.and (hi.and
    (hj.and (hsize.and (Well.slim_small D))))))))
  refine ⟨r,hr,fun w hw => ?_⟩
  obtain ⟨j,v,r,s,t,i,l,hh,u⟩ := h w hw
  exact ⟨j.h,j.flat,j.vis,j.read,u,j.track,j.rates,v,r j.h η j.flat j.vis j.read,
    s j.h,t j.h,hh,i j.h η j.flat,l j.h η j.flat⟩

end Datum
end HeatSelection.Switch
