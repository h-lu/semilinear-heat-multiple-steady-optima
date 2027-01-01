module

public import HeatProof.SplitResidence

/-!
# Lipschitz variation of the density of the restricted symplectic form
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}


def chartModulus (_h : Patch m w d a δ) := Sheet.Jet.coeff2 d δ*w.params.K a*‖w.chart‖

theorem chartModulus_nn : 0 ≤ h.chartModulus := by
  have := Sheet.Jet.coeff2_nn (P := h.planeLift)
  have hh : 0 ≤ w.params.K a := h.jet.nonneg
  unfold chartModulus
  positivity

def densityModulus :=
  8*h.chartModulus*(2*d.coeff δ)

theorem densityModulus_nn : 0 ≤ h.densityModulus := by
  have := h.chartModulus_nn
  have := zero_le_one.trans (d.coeff_large h.planeLift.pos)
  unfold densityModulus
  positivity

theorem density_lip (x y : Spectral.Phase) : |h.density x-h.density y| ≤ h.densityModulus*‖x-y‖ := by
  let T (x : Spectral.Phase) := h.jet.tangent (w.chart x)
  let M := h.chartModulus
  have hp := h.chartModulus_nn
  have he (z : Spectral.Phase) (hz : ‖z‖ = 1) :
      ‖T x z-T y z‖ ≤ M*‖x-y‖ := by
    have hh := h.jet.tangent_diff (w.chart y) (w.chart x) z
    rw [hz,mul_one,← map_sub] at hh
    apply hh.trans
    unfold M chartModulus
    rw [mul_assoc _ ‖w.chart‖]
    exact mul_le_mul_of_nonneg_left (w.chart.le_opNorm _)
      (mul_nonneg (Sheet.Jet.coeff2_nn (P := h.planeLift)) h.jet.nonneg)
  have hb (x z : Spectral.Phase) (hz : ‖z‖ = 1) : ‖T x z‖ ≤ 2*d.coeff δ :=
    ((T x).le_opNorm _).trans (by rw [hz,mul_one];exact h.jet.tangent_bound _)
  have hh := (symp_diff (T y vertical) (T x vertical) (T x horizontal) (T y horizontal)).trans
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (he _ horizontal_norm) two_pos.le)
      (hb _ _ vertical_norm) (norm_nonneg _) (by have : 0 ≤ M := hp;positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (hb _ _ horizontal_norm) two_pos.le)
      (he _ vertical_norm) (norm_nonneg _) (by have := zero_le_one.trans (d.coeff_large h.planeLift.pos);positivity)))
  rw [density,density,← mul_sub,abs_mul,abs_of_pos h.head]
  exact (mul_le_mul h.head_le hh (abs_nonneg _) two_pos.le).trans_eq (by
    unfold densityModulus M;ring)

end Datum.Bounds.Patch
end HeatSelection.Switch
