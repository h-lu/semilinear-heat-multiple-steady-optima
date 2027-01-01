module

public import HeatProof.LocalPlane

/-!
# Mixed data with the center prescribed at an interior time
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

namespace Decay
variable (d : Decay D) {δ M K : ℝ}


theorem radius_mul (hδ : 0 ≤ δ) (hz : δ ≤ z) (r t s : ℝ) :
    Real.exp (δ*|r-s|) ≤ Real.exp (δ*|t-s|)*Real.exp (z*|r-t|) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (abs_sub_le r t s) hδ,
    mul_le_mul_of_nonneg_right hz (abs_nonneg (r-t))]

theorem local_edge (hδ : 0 ≤ δ) (hz : δ ≤ d.k) (hM : 0 ≤ M)
    {x : E g} (hx : ‖x‖ ≤ M*Real.exp (δ*|r-s|)) (ht : |r-t| = l) :
    Real.exp (-(2*d.k)*l)*‖x‖ ≤ M*Real.exp (δ*|t-s|) := by
  have hh := hx.trans (mul_le_mul_of_nonneg_left
    (radius_mul hδ (hz.trans (by linarith only [d.pos] : d.k ≤ 2*d.k)) r t s) hM)
  rw [ht,← mul_assoc] at hh
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm (Real.exp _)]
  exact hh

theorem local_fast (hδ : 0 ≤ δ) (hz : δ ≤ d.k)
    (h : Arc D.ref S X f) (hi : Icc a b ⊆ S) (ht : t ∈ Icc a b) (hM : 0 ≤ M)
    (hl : ‖D.fast (X a)‖ ≤ M*Real.exp (δ*|a-s|))
    (hr : ‖D.fast (X b)‖ ≤ M*Real.exp (δ*|b-s|))
    (hf : ∀ r ∈ Icc a b, ‖f r‖ ≤ M*Real.exp (δ*|r-s|)) :
    ‖D.fast (X t)‖ ≤ (2*d.C + d.C*‖D.fast‖)*M*Real.exp (δ*|t-s|) := by
  have hh := d.bound h.fast (fun _ _ => ⟨D.pos_fast _,D.vel_fast _⟩) hi ht
    (R := ‖D.fast‖*(M*Real.exp (δ*|t-s|))) (by positivity) (by
      intro r hr
      apply (D.fast.le_opNorm _).trans
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hf _ hr).trans (mul_le_mul_of_nonneg_left
        (radius_mul hδ hz r t s) hM)) (norm_nonneg _))
  have he := d.local_edge (t := t) hδ hz hM hl
    ((abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr ht.1)))
  have hj := d.local_edge (t := t) hδ hz hM hr (abs_of_nonneg (sub_nonneg.mpr ht.2))
  linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add he hj) d.cpos.le]

def localCoeff (δ : ℝ) := 2*d.C + d.coeff δ

theorem local_large (hδ : 0 < δ) : 1 ≤ d.localCoeff δ :=
  (d.coeff_large hδ).trans (le_add_of_nonneg_left (mul_nonneg two_pos.le d.cpos.le))

theorem interior (hδ : 0 < δ) (hz : δ ≤ d.k)
    (h : Arc D.ref S X f) (hi : Icc a b ⊆ S) (hs : s ∈ Icc a b)
    (hc : ‖coords D (X s)‖ ≤ M)
    (hl : ‖D.fast (X a)‖ ≤ M*Real.exp (δ*|a-s|))
    (hr : ‖D.fast (X b)‖ ≤ M*Real.exp (δ*|b-s|))
    (hf : ∀ r ∈ Icc a b, ‖f r‖ ≤ M*Real.exp (δ*|r-s|)) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖X t‖ ≤ d.localCoeff δ*M*Real.exp (δ*|t-s|) := by
  have hM := (norm_nonneg _).trans hc
  have hh := d.local_fast hδ.le hz h hi ht hM hl hr hf
  have he := h.plane_from hi hs ht hδ hc hf
  have hj := (norm_le_norm_sub_add (X t) (D.center (X t))).trans (add_le_add hh he)
  unfold localCoeff coeff
  linarith only [hj,mul_nonneg hM (Real.exp_pos (δ*|t-s|)).le]

end Decay

end Spectral
end HeatSelection.Switch
