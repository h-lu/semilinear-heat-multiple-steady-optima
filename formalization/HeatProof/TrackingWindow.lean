module

public import HeatProof.TrackedPath

/-!
# Tracking with the central projection fixed at a cut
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


variable {τ M : ℝ}

def edgeFactor (D : Datum g) := ‖D.fast‖+1

theorem edge_large (D : Datum g) : 1 ≤ edgeFactor D := le_add_of_nonneg_left (norm_nonneg _)

theorem edge_bound {x y : E g} (ht : P.Tracks τ)
    (hy : ‖D.fast y‖ ≤ strength d δ L*‖y‖) (hx : ‖x‖ ≤ M) :
    ‖D.fast (x-y)‖ ≤ strength d δ L*‖x-y‖+edgeFactor D*M := by
  have hh := norm_le_norm_sub_add y x
  rw [norm_sub_rev] at hh
  rw [map_sub]
  apply (norm_sub_le _ _).trans
  unfold edgeFactor
  linarith only [hy,D.fast.le_opNorm x,mul_le_mul_of_nonneg_left hh (P.nonneg.trans P.strength_le),
    mul_le_mul_of_nonneg_right (P.strength_small ht) (norm_nonneg x),
    mul_le_mul_of_nonneg_left hx (show 0 ≤ ‖D.fast‖+1 by positivity)]

theorem moving (ht : P.Tracks τ) (h : P.Orbit S X) (j : P.Orbit S Y)
    (hi : Icc a b ⊆ S) (hs : s ∈ Icc a b)
    (hc : ‖coords D (X s-Y s)‖ ≤ R)
    (hl : ‖D.fast (X a-Y a)‖ ≤ strength d δ L*‖X a-Y a‖+R*Real.exp (τ*|a-s|))
    (hr : ‖D.fast (X b-Y b)‖ ≤ strength d δ L*‖X b-Y b‖+R*Real.exp (τ*|b-s|))
    (t : ℝ) (hh : t ∈ Icc a b) :
    ‖X t-Y t‖ ≤ 2*d.localCoeff τ*R*Real.exp (τ*|t-s|) := by
  have hR := (norm_nonneg _).trans hc
  refine d.finite_absorb ht.1 ht.2.1 (Arc.sub h j) hi hs (P.nonneg.trans P.strength_le)
    ht.2.2 hc hl hr ?_ t hh
  intro r _
  exact (P.lip _ _).trans ((mul_le_mul_of_nonneg_right P.strength_le
    (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))

def trackingFactor (d : Decay D) (τ : ℝ) := 2*d.localCoeff τ*edgeFactor D

theorem tracking_pos (d : Decay D) (hτ : 0 < τ) : 0 < trackingFactor d τ :=
  mul_pos (mul_pos two_pos (one_pos.trans_le (d.local_large hτ))) (one_pos.trans_le (edge_large D))

theorem track (ht : P.Tracks τ) (h : P.Orbit S X) (hi : Icc a b ⊆ S)
    (hs : s ∈ Icc a b)
    (hl : ‖X a‖ ≤ M*Real.exp (τ*|a-s|)) (hr : ‖X b‖ ≤ M*Real.exp (τ*|b-s|))
    (t : ℝ) (hh : t ∈ Icc a b) :
    ‖X t-P.shadow X s t‖ ≤ trackingFactor d τ*M*Real.exp (τ*|t-s|) := by
  have hM := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hl) (Real.exp_pos _)
  have hj := P.shadow_entire X s
  have hK := zero_le_one.trans (edge_large D)
  rw [trackingFactor,mul_assoc (2*d.localCoeff τ)]
  apply P.moving ht h (hj.1.mono (subset_univ _)) hi hs _ _ _ t hh
  · rw [map_sub,P.shadow_center,sub_self,norm_zero]
    exact mul_nonneg hK hM
  · rw [mul_assoc (edgeFactor D)]
    exact P.edge_bound ht (P.fast_size hj a) hl
  rw [mul_assoc (edgeFactor D)]
  exact P.edge_bound ht (P.fast_size hj b) hr

end Sheet

end Spectral
end HeatSelection.Switch
