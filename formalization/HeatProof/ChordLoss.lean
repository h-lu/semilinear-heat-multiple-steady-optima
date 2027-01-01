module

public import HeatProof.SteadyChord

/-!
# Exact chord energy and its negative upper bound
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b}

namespace Fits
variable (h : b.Fits w)
include h

theorem loss_scaling (c : ℝ) : w.loss (c • w.a) =
    2*w.ε*(⟪c • w.r,Shape (c • w.a)⟫_ℝ - c^2*⟪w.r,Shape w.a⟫_ℝ) -
      w.l*(D.readout (c • w.a)-c^2*D.readout w.a) := by
  have hh := h.tie
  rw [h.loss_eq,h.recover] at hh
  rw [h.loss_eq]
  simp only [map_smul,h.recover,real_inner_smul_left,real_inner_smul_right]
  linarith only [congrArg (c^2 * ·) hh]

theorem chord_energy (z : ℝ) : w.params.hamilton (w.chord z) (w.residual z) =
    -w.loss (z • w.A)/2 := by
  have he : z • w.A = (z/w.d) • w.a := congrArg Prod.fst (w.chord_ratio z)
  rw [w.chord_cost,he,h.loss_scaling]
  ring

end Fits

theorem Valid.chord_upper (h : Valid m w) {z : ℝ} (hz : |z-w.d| ≤ 1) :
    w.params.hamilton (w.chord z) (w.residual z) ≤ -(m.coef/2)*(z*(z-w.d))^2 := by
  have hh := h.good.lower h.fits (z • w.A)
  have hi : (z*(z-w.d))^2 ≤ z^2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [Well.barrier,w.chord_coord,w.axis_off,Well.land,min_eq_left hi,norm_zero,
    zero_pow (by norm_num : 2 ≠ 0),add_zero,mul_zero,zero_add] at hh
  rw [h.fits.chord_energy]
  linarith only [hh]

end Datum.Bounds
end HeatSelection.Switch
