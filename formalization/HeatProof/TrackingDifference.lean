module

public import HeatProof.TrackingForce

/-!
# Uniform exponential tracking of differences in the actual pair space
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

def compareFactor (d : Decay D) (τ L A M : ℝ) :=
  2*d.localCoeff τ*mixFactor d τ L A M

include j

theorem compare_pos (ht : P.Tracks τ) (hM : 0 ≤ M) : 0 < compareFactor d τ L A M :=
  mul_pos (mul_pos two_pos (one_pos.trans_le (d.local_large ht.1)))
    ((one_pos.trans_le (edge_large D)).trans_le (j.mix_edge ht hM))

theorem track_difference (ht : P.Tracks τ) (h : P.Orbit S X) (k : P.Orbit S Y)
    (hi : Icc a b ⊆ S) (hs : s ∈ Icc a b) (ha : l ≤ s-a) (hb : l ≤ b-s)
    (hl : ‖X a‖ ≤ M) (hr : ‖X b‖ ≤ M)
    (hu : ∀ t ∈ Icc a b, ‖X t-Y t‖ ≤ R) (t : ℝ) (hh : t ∈ Icc a b) :
    ‖X t-Y t-(P.shadow X s t-P.shadow Y s t)‖ ≤
      compareFactor d τ L A M * R * Real.exp (-τ*l) * Real.exp (τ*|t-s|) := by
  have h₁ := (P.shadow_entire X s).1.mono (subset_univ S)
  have h₂ := (P.shadow_entire Y s).1.mono (subset_univ S)
  have hM := (norm_nonneg _).trans hl
  have hab := hs.1.trans hs.2
  have hR := (norm_nonneg _).trans (hu _ hs)
  have he := (Arc.sub h k).sub (h₁.sub h₂)
  have hp : ‖coords D ((X-Y-(P.shadow X s-P.shadow Y s)) s)‖ ≤
      mixFactor d τ L A M*R*Real.exp (-τ*l) := by
    simp only [Pi.sub_apply,map_sub,P.shadow_center,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg
      ((zero_le_one.trans (edge_large D)).trans (j.mix_edge ht hM)) hR) (Real.exp_pos _).le
  have hb' := j.edge (s := s) ht hM (hb.trans (le_abs_self _)) (hu b (right_mem_Icc.mpr hab))
  have ha' := j.edge (s := s) ht hM (ha.trans (by rw [abs_sub_comm];exact le_abs_self _ :
    s-a ≤ |a-s|)) (hu a (left_mem_Icc.mpr hab))
  have hn := d.finite_absorb ht.1 ht.2.1 he hi hs (P.nonneg.trans P.strength_le)
    ht.2.2 hp ha' hb' (fun r hr' => j.force ht h hi hs ha hb hl hr r (Y r)
      (hu r hr') (P.shadow Y s r)) t hh
  apply hn.trans
  unfold compareFactor
  exact le_of_eq (by ring)

end Jet

end Sheet

end Spectral
end HeatSelection.Switch
