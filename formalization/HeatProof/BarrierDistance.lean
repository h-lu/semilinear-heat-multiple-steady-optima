module

public import HeatProof.TwoCritical

/-!
# Quadratic distance to the nearer of the two wells
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


def slopeGap := min (w.d^2/4) 1

theorem slopeGap_pos : 0 < w.slopeGap := by
  have := w.d_pos
  unfold slopeGap
  positivity

theorem land_lower (z : ℝ) : w.slopeGap*min (z^2) ((z-w.d)^2) ≤ w.land z := by
  have hp := w.slopeGap_pos.le
  have hh : w.slopeGap ≤ w.d^2/4 := min_le_left _ _
  have ht : w.slopeGap ≤ 1 := min_le_right _ _
  apply le_min
  · rw [mul_pow]
    rcases le_total (z^2) ((z-w.d)^2) with he|he
    · rw [min_eq_left he,mul_comm (z^2)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [he,hh,sq_nonneg (2*z-w.d)]
    rw [min_eq_right he]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [he,hh,sq_nonneg (2*z-w.d)]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hp).trans
    (mul_le_of_le_one_left (sq_nonneg z) ht)

def priceFactor := 2*(1+‖w.A‖^2/w.slopeGap)

theorem priceFactor_pos : 0 < w.priceFactor := by
  have := w.slopeGap_pos
  unfold priceFactor
  positivity

theorem nearest (x : H g) :
    ∃ z : H g, (z = w.a ∨ z = 0) ∧ ‖x-z‖^2 ≤ w.priceFactor*w.barrier x := by
  let t := w.coord x
  have ht : ∃ u : ℝ, (u = w.d ∨ u = 0) ∧ w.slopeGap*(t-u)^2 ≤ w.land t := by
    have hi := w.land_lower t
    rcases le_total (t^2) ((t-w.d)^2) with h|h
    · rw [min_eq_left h] at hi
      exact ⟨0,Or.inr rfl,by rwa [sub_zero]⟩
    rw [min_eq_right h] at hi
    exact ⟨w.d,Or.inl rfl,hi⟩
  obtain ⟨u,hu,h⟩ := ht
  refine ⟨u • w.A,?_,?_⟩
  · rcases hu with rfl|rfl
    · exact Or.inl w.unscale_a
    exact Or.inr (zero_smul _ _)
  have hh : x-u • w.A = w.off x + (t-u) • w.A := by
    unfold off t; rw [sub_smul]; abel
  rw [hh]
  apply (add_norm_sq _ _).trans
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,priceFactor]
  have he := mul_le_mul_of_nonneg_left
    ((le_div_iff₀' w.slopeGap_pos).mpr (h.trans (le_add_of_nonneg_right (sq_nonneg ‖w.off x‖))))
    (sq_nonneg ‖w.A‖)
  have hl : ‖w.off x‖^2 ≤ w.barrier x := le_add_of_nonneg_left (w.land_nn _)
  change ‖w.A‖^2*(t-u)^2 ≤ ‖w.A‖^2*(w.barrier x/w.slopeGap) at he
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at he
  linarith only [he,hl]

end Datum.Well
end HeatSelection.Switch
