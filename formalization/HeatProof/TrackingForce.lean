module

public import HeatProof.TrackingSup

/-!
# Source and endpoint bounds for differences of tracking errors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}

namespace Sheet
variable {d : Decay D} {δ L : ℝ} (P : Sheet d δ L) {x y : Phase}

namespace Jet
variable {P} {A : ℝ} (j : Jet P A) {u v : Phase}


variable {τ M : ℝ}

def mixFactor (d : Decay D) (τ L A M : ℝ) :=
  edgeFactor D+A*supTrack d τ*M+2*L*Real.exp τ

include j in
theorem mix_edge (ht : P.Tracks τ) (hM : 0 ≤ M) :
    edgeFactor D ≤ mixFactor d τ L A M := by
  have hh := supTrack_nn d ht.1
  have hn := j.nonneg
  have hl := P.nonneg
  unfold mixFactor
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

include j in
theorem force (ht : P.Tracks τ) (h : P.Orbit S X) (hi : Icc a b ⊆ S)
    (hs : s ∈ Icc a b) (ha : l ≤ s-a) (hb : l ≤ b-s)
    (hl : ‖X a‖ ≤ M) (hr : ‖X b‖ ≤ M) (t : ℝ) (y : E g)
    (hy : ‖X t-y‖ ≤ R) (w : E g) :
    ‖P.field (X t)-P.field y-(P.field (P.shadow X s t)-P.field w)‖ ≤
      strength d δ L*‖X t-y-(P.shadow X s t-w)‖+
        mixFactor d τ L A M*R*Real.exp (-τ*l)*Real.exp (τ*|t-s|) := by
  have hM := (norm_nonneg _).trans hl
  have hR := (norm_nonneg _).trans hy
  have h₁ := supTrack_nn d ht.1
  have h₂ := j.nonneg
  have h₃ := P.nonneg
  have h₄ := zero_le_one.trans (edge_large D)
  by_cases hm : t-a < 1 ∨ b-t < 1
  · apply (coarse_increment (P := P) _ _ _ _).trans
    refine add_le_add (mul_le_mul_of_nonneg_right P.strength_le (norm_nonneg _)) ?_
    apply (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*L)).trans
    have he := endpoint_scale hm ht.1.le ha hb
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ 2*L*R) he).trans
    unfold mixFactor
    linarith only [show 0 ≤ (edgeFactor D+A*supTrack d τ*M)*R*Real.exp (-τ*l)*
      Real.exp (τ*|t-s|) by positivity]
  push Not at hm
  have hj := P.track_sup ht h hi hs ha hb hl hr t (Icc_subset_Icc
    (by linarith only [hm.1]) (by linarith only [hm.2]))
  apply (j.increment hj w y).trans
  refine add_le_add (mul_le_mul_of_nonneg_right P.strength_le (norm_nonneg _)) ?_
  apply (mul_le_mul_of_nonneg_left hy (by positivity)).trans
  unfold mixFactor
  linarith only [show 0 ≤ (edgeFactor D+2*L*Real.exp τ)*R*Real.exp (-τ*l)*
    Real.exp (τ*|t-s|) by positivity]

include j in
theorem edge (ht : P.Tracks τ) (hM : 0 ≤ M) (he : l ≤ |t-s|) (hu : ‖X t-Y t‖ ≤ R) :
    ‖D.fast (X t-Y t-(P.shadow X s t-P.shadow Y s t))‖ ≤
      strength d δ L*‖X t-Y t-(P.shadow X s t-P.shadow Y s t)‖+
        mixFactor d τ L A M*R*Real.exp (-τ*l)*Real.exp (τ*|t-s|) := by
  have hR := (norm_nonneg _).trans hu
  apply (P.edge_bound ht (P.fast_lipschitz (P.shadow_entire X s)
    (P.shadow_entire Y s) t) hu).trans
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right (j.mix_edge ht hM) hR).trans
    (edge_scale ht.1.le he (mul_nonneg
      ((zero_le_one.trans (edge_large D)).trans (j.mix_edge ht hM)) hR))

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
