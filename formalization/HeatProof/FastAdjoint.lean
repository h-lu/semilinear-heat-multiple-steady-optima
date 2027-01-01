module

public import HeatProof.TransverseBounds

/-!
# Adjoint coercivity after subtracting the stationary component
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


def coupling := D.threshold • D.mulN

theorem adj_pair (h : Graph D.ref X Y) :
    ‖X.2‖^2 ≤ ⟪X.2,Y.2⟫_ℝ + ⟪X.2,D.coupling X.1⟫_ℝ := by
  have hh := (second_eq h).energy D.hg
  change HeatSelection.gap g * ‖X.2‖^2 ≤ -⟪X.2,-D.coupling X.1+X.2-Y.2⟫_ℝ at hh
  rw [inner_sub_right,inner_add_right,inner_neg_right,real_inner_self_eq_norm_sq] at hh
  linarith only [hh,mul_nonneg (HeatSelection.gap_pos D.hg).le (sq_nonneg ‖X.2‖)]

theorem state_pair (h : Graph D.ref X Y) :
    ⟪X.1,Y.1⟫_ℝ ≤ ⟪X.1,inside D.hg X.2⟫_ℝ - ‖X.1‖^2 := by
  have hh := (first_eq h).energy D.hg
  rw [ContinuousLinearMap.id_apply,inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq] at hh
  linarith only [hh,mul_nonneg (HeatSelection.gap_pos D.hg).le (sq_nonneg ‖X.1‖)]

theorem square_inner (x z : H g) :
    4*⟪x,z⟫_ℝ ≤ ‖x‖^2 + 4*‖z‖^2 := by
  nlinarith only [(le_abs_self _).trans (abs_real_inner_le_norm x z),sq_nonneg (‖x‖-2*‖z‖)]

theorem pair_lower (h : Graph D.ref X Y) :
    ‖(D.transverse X).2‖^2 ≤
      2*⟪(D.transverse X).2,(D.transverse Y).2⟫_ℝ +
      2*(‖D.coupling‖^2 * ‖(D.transverse X).1‖^2+‖D.P‖^2*(D.read Y)^2) := by
  have he := D.adj_pair (D.transverse_graph h)
  let z := (D.transverse X).2
  let f := D.coupling (D.transverse X).1
  have ha := square_inner z f
  have hb := square_inner z (D.read Y • D.P)
  have hc := pow_le_pow_left₀ (norm_nonneg _) (D.coupling.le_opNorm (D.transverse X).1) 2
  rw [mul_pow] at hc
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hb
  rw [D.transverse_eq Y,Prod.snd_sub,Prod.smul_snd,axisPair,inner_sub_right]
  unfold z f at *
  linarith only [he,ha,hb,hc]

namespace Bounds
variable {D} (b : Bounds D)

theorem adjoint_gap :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃X Y : E g⦄, Graph D.ref X Y →
      ‖(D.transverse X).2‖^2 ≤
        2*⟪(D.transverse X).2,(D.transverse Y).2⟫_ℝ + C*b.deficit X Y := by
  obtain ⟨k,hk,hb⟩ := b.projected_gap
  refine ⟨1+2*(‖D.coupling‖^2/k+‖D.P‖^2*(‖D.Y‖/‖D.Y‖^2)^2),by positivity,?_⟩
  intro X Y h
  have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀' hk).mpr (hb h)) (sq_nonneg ‖D.coupling‖)
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (b.read_sq h) (sq_nonneg ‖D.P‖)
  linarith only [h₁,h₂,D.pair_lower h,b.nonnegative h]

end Bounds

end Datum
end HeatSelection.Switch
