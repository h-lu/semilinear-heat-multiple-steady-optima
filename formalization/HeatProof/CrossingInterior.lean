module

public import HeatProof.CrossingDistance

/-!
# Every long crossing segment separated from the other well has a small interior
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

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l


variable {η c M A B : ℝ}

theorem spend (hs : s ∈ S) (ht : t ∈ S) (ho : s ≤ t)
    (hc : ∀ r ∈ Icc s t, c ≤ (h.dynamics (z r)).1) : c*(t-s) ≤ 1 := by
  have hh := advance ho (fun r _ => l.qderiv r) hc
  linarith only [hh,h.extent_lt,abs_le.mp (l.pos_le hs),abs_le.mp (l.pos_le ht)]

theorem draw (u : h.Flat η) (i : Bool) (hc : 0 < c) (hM : 0 < M)
    (hi : Icc A B ⊆ S) (ht : t ∈ Icc (A+M) (B-M))
    (he : 0 < h.energy (z t)) (hv : 0 < (z t).2)
    (hf : ∀ s ∈ Icc A B, c ≤ |(z s).1-w.location (!i)|) :
    c*|(z t).1-w.location i| / (2*ratio m)*M ≤ 1 := by
  have hh : t ∈ Icc A B := ⟨by linarith only [ht.1,hM],by linarith only [ht.2,hM]⟩
  have hj := hi hh
  have hm := (l.increasing u hj he hv).monotoneOn
  have hb (s) (hs : s ∈ Icc A B)
      (hl : |(z t).1-w.location i| ≤ |(z s).1-w.location i|) :
      c*|(z t).1-w.location i|/(2*ratio m) ≤ (h.dynamics (z s)).1 := by
    apply (div_le_iff₀' (mul_pos two_pos (ratio_pos _))).mpr
    exact (mul_le_mul_of_nonneg_left hl hc.le).trans
      (u.required_speed i (l.inside s (hi hs)) ((l.conserve hj (hi hs)) ▸ he)
        (l.vel_pos u hj he hv (hi hs)) (hf _ hs))
  rcases le_total (z t).1 (w.location i) with hx|hx
  · have hs : t-M ∈ Icc A B :=
      ⟨by linarith only [ht.1],(sub_le_self _ hM.le).trans hh.2⟩
    have hs' := l.spend (c := c*|(z t).1-w.location i|/(2*ratio m)) (hi hs) hj
      (sub_le_self _ hM.le)
    rw [sub_sub_cancel] at hs'
    apply hs'
    intro r hr
    have hk := Icc_subset_Icc hs.1 hh.2 hr
    apply hb _ hk
    have hp : (z r).1 ≤ (z t).1 := hm (hi hk) hj hr.2
    rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos (sub_nonpos.mpr (hp.trans hx))]
    linarith only [hp]
  have hs : t+M ∈ Icc A B :=
    ⟨hh.1.trans (le_add_of_nonneg_right hM.le),by linarith only [ht.2]⟩
  have hs' := l.spend (c := c*|(z t).1-w.location i|/(2*ratio m)) hj (hi hs)
    (le_add_of_nonneg_right hM.le)
  rw [add_sub_cancel_left] at hs'
  apply hs'
  intro r hr
  have hk := Icc_subset_Icc hh.1 hs.2 hr
  apply hb _ hk
  have hp : (z t).1 ≤ (z r).1 := hm hj (hi hk) hr.1
  rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr (hx.trans hp))]
  linarith only [hp]

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
