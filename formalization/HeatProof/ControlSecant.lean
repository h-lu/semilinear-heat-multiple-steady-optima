module

public import HeatProof.SignedRemainder

/-!
# The pointwise secant inequality for the shifted adjoint source
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}


theorem slope_fraction (x y : ℝ) :
    ∃ k ∈ Icc (0:ℝ) 1, slope x-slope y = k*(x-y) := by
  rcases lt_trichotomy x y with hl|he|hl
  · refine ⟨(slope y-slope x)/(y-x),⟨div_nonneg (sub_nonneg.mpr (slope_mono hl.le))
      (sub_nonneg.mpr hl.le),?_⟩,?_⟩
    · rw [div_le_one (sub_pos.mpr hl)]
      exact (le_abs_self _).trans ((slope_dist y x).trans_eq
        (abs_of_nonneg (sub_nonneg.mpr hl.le)))
    rw [← neg_sub y x, mul_neg,div_mul_cancel₀ _ (sub_pos.mpr hl).ne',neg_sub]
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by rw [he,zero_mul,sub_self]⟩
  refine ⟨(slope x-slope y)/(x-y),⟨div_nonneg (sub_nonneg.mpr (slope_mono hl.le))
    (sub_nonneg.mpr hl.le),?_⟩,(div_mul_cancel₀ _ (sub_pos.mpr hl).ne').symm⟩
  rw [div_le_one (sub_pos.mpr hl)]
  exact (le_abs_self _).trans ((slope_dist x y).trans_eq (abs_of_nonneg (sub_nonneg.mpr hl.le)))

/-- The error is of first order in ε even where the absolute size of the adjoint is of
order 1/ε. The lower bound on the diagonal coefficient is essential here. -/
theorem secant_square {A B H u v ε : ℝ} (hh : 1 ≤ H) (he : 0 < ε) (hu : ε ≤ 1)
    (ha : -ε*H ≤ A) (hb : A ≤ H) (hc : |B| ≤ ε) :
    (A*u+B*v)^2 ≤ 2*H*(u*(A*u+B*v)) + (7*H^2)*ε*(u^2+v^2) := by
  have hd := sub_nonneg.mpr ha
  have hf : A^2 ≤ H*A+2*ε*H^2 := by
    have h₁ := mul_nonneg hd (sub_nonneg.mpr hb)
    have h₂ := mul_nonneg (mul_nonneg he.le (show 0 ≤ H by linarith)) hd
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith only [he,hu])
      (sq_nonneg H)]
  have hg : B^2 ≤ ε := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at h₁
    nlinarith only [h₁,he,hu]
  have hi : -(ε*(u^2+v^2)) ≤ 2*u*(B*v) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr (abs_le.mp hc).2) (sq_nonneg (u-v))
    have h₂ := mul_nonneg (sub_nonneg.mpr (abs_le.mp hc).1) (sq_nonneg (u+v))
    linarith only [h₁,h₂]
  have hn := mul_nonneg he.le (add_nonneg (sq_nonneg u) (sq_nonneg v))
  have hq : H ≤ H^2 := by nlinarith only [hh]
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg u),mul_le_mul_of_nonneg_right hg
    (sq_nonneg v),mul_le_mul_of_nonneg_left hi (show 0 ≤ H by linarith),sq_nonneg (A*u-B*v),
    mul_le_mul_of_nonneg_right hq hn, mul_le_mul_of_nonneg_right (hh.trans hq) hn,
    mul_nonneg (mul_nonneg (sq_nonneg H) he.le) (sq_nonneg v),mul_nonneg he.le (sq_nonneg u)]

end Datum
end HeatSelection.Switch
