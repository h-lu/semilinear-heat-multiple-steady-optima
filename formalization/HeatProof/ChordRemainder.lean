module

public import HeatProof.ChordLower

/-!
# A residual vanishing at both ends of a stationary chord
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


namespace Sheet.Jet
variable {d : Decay D} {δ L A : ℝ} {P : Sheet d δ L} (j : Jet P A)
    {x : E g} {M : ℝ}

theorem chord_error (hx : PairBound x M) (s t : ℝ) :
    ‖P.field (s • x)-P.field (t • x)-(s-t) • j.J (t • x) x‖ ≤
      A*M*‖x‖*(s-t)^2 := by
  have hh := j.remain (z := s • x) (w := t • x)
    (by rw [← sub_smul]; exact hx.smul (s-t) : PairBound (s • x-t • x) (‖s-t‖*M))
  rw [← sub_smul,map_smul,norm_smul] at hh
  apply hh.trans
  rw [Real.norm_eq_abs]
  exact le_of_eq (by
    rw [show A*(|s-t| * M)*(|s-t| * ‖x‖) = A*M*‖x‖ * |s-t|^2 by ring,sq_abs])

include j in
theorem chord_bound (hx : PairBound x M) (hc : 0 < c) (t : ℝ) (ht : t = 0 ∨ t = c) (z : ℝ) :
    ‖P.field (z • x)-(z/c) • P.field (c • x)‖ ≤
      A*M*‖x‖*((z-t)^2+|z-t| * c) := by
  let J := j.J (t • x) x
  let r := P.field (c • x)-c • J
  have hr : ‖r‖ ≤ A*M*‖x‖*c^2 := by
    rcases ht with rfl|rfl
    · simpa only [r,J,zero_smul,P.zero,sub_zero] using j.chord_error hx c 0
    have hh := j.chord_error hx 0 t
    rw [zero_smul,P.zero,zero_sub,zero_sub,neg_smul,← neg_sub',norm_neg,neg_sq] at hh
    exact hh
  have hr' : ‖((z-t)/c) • r‖ ≤ A*M*‖x‖*(|z-t| * c) := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hc]
    apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ |z-t|/c)).trans
    exact le_of_eq (by field_simp)
  have he : P.field (z • x)-(z/c) • P.field (c • x) =
      (P.field (z • x)-P.field (t • x)-(z-t) • J)-((z-t)/c) • r := by
    have h₁ : P.field (t • x) = (t/c) • P.field (c • x) := by
      rcases ht with rfl|rfl
      · simp [P.zero]
      rw [div_self hc.ne',one_smul]
    unfold r
    rw [h₁,smul_sub,smul_smul,div_mul_cancel₀ _ hc.ne',sub_div,sub_smul (z/c)]
    abel
  rw [he,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (j.chord_error hx z t) hr')

include j in
theorem double_bound (hx : PairBound x M) (hc : 0 < c) (z : ℝ) :
    ‖P.field (z • x)-(z/c) • P.field (c • x)‖ ≤
      3*A*M*‖x‖ * |z*(z-c)| := by
  have hh := (abs_sub_le c z 0)
  rw [sub_zero,sub_zero,abs_of_pos hc,abs_sub_comm c] at hh
  have hn := mul_nonneg (mul_nonneg j.nonneg (Local.pair_nn D.hg hx)) (norm_nonneg x)
  rw [abs_mul]
  rcases le_total |z| |z-c| with hl|hl
  · apply (j.chord_bound hx hc 0 (Or.inl rfl) z).trans
    rw [sub_zero,← sq_abs z]
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hl,hh] :
      |z|+c ≤ 3 * |z-c|) (mul_nonneg hn (abs_nonneg z))]
  apply (j.chord_bound hx hc c (Or.inr rfl) z).trans
  rw [← sq_abs (z-c)]
  linarith only [mul_le_mul_of_nonneg_left (by linarith only [hl,hh] :
    |z-c|+c ≤ 3 * |z|) (mul_nonneg hn (abs_nonneg (z-c)))]

end Sheet.Jet

end Spectral
end HeatSelection.Switch
