module

public import HeatProof.MixedNorm

/-!
# Spatial control of the tracking error away from the two ends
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

theorem endpoint_scale (ha : t-a < 1 ∨ b-t < 1)
    (hτ : 0 ≤ τ) (hs : l ≤ s-a) (hs' : l ≤ b-s) :
    1 ≤ Real.exp τ*Real.exp (-τ*l)*Real.exp (τ*|t-s|) := by
  rw [← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
  have hh : 0 ≤ 1-l+|t-s| := by
    rcases ha with he|he
    · linarith only [hs,he,neg_le_abs (t-s)]
    linarith only [hs',he,le_abs_self (t-s)]
  linarith only [mul_nonneg hτ hh]

theorem edge_scale (hτ : 0 ≤ τ) (hs : l ≤ |a-s|) (hM : 0 ≤ M) :
    M ≤ M*Real.exp (-τ*l)*Real.exp (τ*|a-s|) := by
  rw [mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_right hM (Real.one_le_exp_iff.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hs hτ]))

theorem close_to (ht : P.Tracks τ) (h : P.Orbit S X) (hi : Icc a b ⊆ S)
    (hs : s ∈ Icc a b) (ha : l ≤ s-a) (hb : l ≤ b-s)
    (hl : ‖X a‖ ≤ M) (hr : ‖X b‖ ≤ M) (t : ℝ) (hh : t ∈ Icc a b) :
    ‖X t-P.shadow X s t‖ ≤ trackingFactor d τ*M*Real.exp (-τ*l)*Real.exp (τ*|t-s|) := by
  have hM := (norm_nonneg _).trans hl
  rw [mul_assoc (trackingFactor d τ) M]
  exact P.track ht h hi hs
    (hl.trans (edge_scale ht.1.le (ha.trans (by rw [abs_sub_comm]; exact le_abs_self _)) hM))
    (hr.trans (edge_scale ht.1.le (hb.trans (le_abs_self _)) hM)) t hh

def supTrack (d : Decay D) (τ : ℝ) :=
  supFactor D.ref τ (trackingFactor d τ) (trackingFactor d τ)

theorem supTrack_nn (d : Decay D) (hτ : 0 < τ) : 0 ≤ supTrack d τ :=
  supFactor_nonneg _ _ (tracking_pos d hτ).le (tracking_pos d hτ).le

theorem track_sup (ht : P.Tracks τ) (h : P.Orbit S X) (hi : Icc a b ⊆ S)
    (hs : s ∈ Icc a b) (ha : l ≤ s-a) (hb : l ≤ b-s)
    (hl : ‖X a‖ ≤ M) (hr : ‖X b‖ ≤ M) (t : ℝ) (hh : Icc (t-1) (t+1) ⊆ Icc a b) :
    PairBound (P.shadow X s t-X t)
      (supTrack d τ*M*Real.exp (-τ*l)*Real.exp (τ*|t-s|)) := by
  let K := trackingFactor d τ*M*Real.exp (-τ*l)*Real.exp (τ*|t-s|)*Real.exp τ
  have hx (r : ℝ) (hr' : r ∈ Icc (t-1) (t+1)) : ‖P.shadow X s r-X r‖ ≤ K := by
    rw [norm_sub_rev]
    apply (P.close_to ht h hi hs ha hb hl hr _ (hh hr')).trans
    unfold K
    rw [mul_assoc _ (Real.exp (τ*|t-s|))]
    have hM := (norm_nonneg _).trans hl
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
      (mul_nonneg (tracking_pos d ht.1).le hM) (Real.exp_pos _).le)
    exact (Decay.radius_mul ht.1.le (le_refl τ) _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right ht.1.le
        (abs_le.mpr ⟨by linarith only [hr'.1],by linarith only [hr'.2]⟩))) (Real.exp_pos _).le)
  have hK := (norm_nonneg _).trans (hx t ⟨sub_le_self _ zero_le_one,le_add_of_nonneg_right zero_le_one⟩)
  have hu := (((P.shadow_entire X s).1.mono (subset_univ S)).sub h).window_sup D.hg
    (hh.trans hi) hK hK hx (by
      intro r hr
      exact (P.lip _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) P.small_one).trans (hx r hr)))
  apply hu.mono
  unfold supTrack supFactor smoothSize K
  exact le_of_eq (by ring)

end Sheet

end Spectral
end HeatSelection.Switch
