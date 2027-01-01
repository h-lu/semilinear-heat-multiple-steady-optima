module

public import HeatProof.TransversePair

/-!
# The two errors controlled by the reference quadratic form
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

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}

namespace Bounds
variable {D} (b : Bounds D)


def mismatch (X : E g) := cut (du_le_dx D.hg) (X.2-b.refPair.Q X.1)

theorem mismatch_sq (h : Graph D.ref X Y) : ‖b.mismatch X‖^2 ≤ b.deficit X Y :=
  le_trans (le_add_of_nonneg_right
    (mul_nonneg (mul_pos two_pos b.low_pos).le (sq_nonneg _))) (b.lower h)

theorem read_sq (h : Graph D.ref X Y) :
    (D.read Y)^2 ≤ (‖D.Y‖/(‖D.Y‖^2))^2 * b.deficit X Y := by
  have hl := (abs_real_inner_le_norm (b.mismatch X) (cut (du_le_dx D.hg) D.Y)).trans
    (mul_le_mul_of_nonneg_left (cut_norm (du_le_dx D.hg) D.Y) (norm_nonneg _))
  have he : |D.read Y| ≤ ‖D.Y‖/‖D.Y‖^2 * ‖b.mismatch X‖ := by
    rw [b.read_derivative h,abs_div,abs_of_nonneg (sq_nonneg ‖D.Y‖),div_mul_eq_mul_div,mul_comm]
    exact div_le_div_of_nonneg_right hl (sq_nonneg _)
  have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (b.mismatch_sq h) (sq_nonneg _))

theorem orthogonal_gap :
    ∃ k : ℝ, 0 < k ∧ ∀ ⦃X Y : E g⦄, Graph D.ref X Y →
      ⟪X.1,D.Y⟫_ℝ = 0 → k*‖X.1‖^2 ≤ b.deficit X Y := by
  obtain ⟨k,hk,hb⟩ := b.ground.on_sphere D.hg
  have hp := b.low_pos
  refine ⟨2*b.bottom*k^2,by positivity,?_⟩
  intro X Y h ho
  by_cases hz : X.1 = 0
  · simpa only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using b.nonnegative h
  have hn := norm_pos_iff.mpr hz
  have hu := hb (‖X.1‖⁻¹ • X.1)
    (by rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])
  rw [map_smul,map_smul,← smul_sub,norm_smul_of_nonneg (by positivity),real_inner_smul_left,
    ho,mul_zero,abs_zero,add_zero,le_inv_mul_iff₀ hn,mul_comm ‖X.1‖ k] at hu
  rw [mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (by positivity)).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans (b.lower h))

theorem projected_gap :
    ∃ k : ℝ, 0 < k ∧ ∀ ⦃X Y : E g⦄, Graph D.ref X Y →
      k*‖(D.transverse X).1‖^2 ≤ b.deficit X Y := by
  obtain ⟨k,hk,hb⟩ := b.orthogonal_gap
  exact ⟨k,hk,fun X _ h => (hb (D.transverse_graph h) (D.transverse_orth X)).trans_eq
    (b.deficit_transverse h)⟩

end Bounds

end Datum
end HeatSelection.Switch
