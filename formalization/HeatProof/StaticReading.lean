module

public import HeatProof.PrincipalAxis

/-!
# Exact scalar denominator of the stationary quotient
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable (D : Datum g)


/-- Only the reaction enters stationarity, independently of the tracking parameters. -/
def Static (ε : ℝ) (y : H g) (u : U g) := Steady (family g D.N ε 1 0) y u

def readout (y : H g) := 2 * ⟪bump D.test,Shape y⟫_ℝ

theorem cont_readout : Continuous D.readout :=
  continuous_const.mul (continuous_const.inner shape_cont)

theorem readout_nn (y : H g) : 0 ≤ D.readout y := by
  unfold readout
  rw [L2.inner_def]
  refine mul_nonneg zero_le_two (integral_nonneg_of_ae ?_)
  filter_upwards [bump_eq D.test,Shape_ae y] with ξ hn hs
  rw [Real.inner_apply,hn,hs]
  exact mul_nonneg (D.pos _) (shape_nonneg _)

theorem readout_eq (y : H g) : D.readout y = D.moment y - D.moment (Shape y) := by
  rw [readout,moment,moment,L2.inner_def,L2.inner_def,L2.inner_def,← integral_const_mul,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [D.mulN_ae y,D.mulN_ae (Shape y),bump_eq D.test,Shape_ae y]
    with ξ h₁ h₂ he hs
  simp only [Real.inner_apply,h₁,h₂,he,hs]
  linarith only [congrArg (D.N ξ * ·) (shape_sq (y ξ))]

theorem readout_le (y : H g) : D.readout y ≤ D.moment y := by
  rw [D.readout_eq]
  exact sub_le_self _ (D.moment_nonneg _)

theorem psi_eq (β Λ : ℝ) (y : H g) (u : U g) :
    2 * psi D.test β Λ y u =
      ‖u‖^2 + β*‖observe g y‖^2 - Λ * D.readout y := by
  rw [psi,readout]
  ring

theorem shape_norm (y : H g) : ‖Shape y‖ ≤ ‖y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Shape_ae y] with ξ he
  rw [he,Real.norm_eq_abs,abs_of_nonneg (shape_nonneg _),Real.norm_eq_abs]
  exact shape_le _

theorem shape_product {C : ℝ} {y : H g} (hb : BoundedBy y C) : ‖Shape y‖ ≤ C*‖y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb,Shape_ae y] with ξ hx he
  rw [he,Real.norm_eq_abs,abs_of_nonneg (shape_nonneg _),Real.norm_eq_abs]
  nlinarith only [shape_nonneg (y ξ),shape_sq (y ξ),sq_nonneg (shape (y ξ)),
    mul_le_mul_of_nonneg_right hx (abs_nonneg (y ξ)),sq_abs (y ξ)]

variable {y : H g} {u : U g}

theorem static_model (he : |ε| ≤ 1) : Model (family g D.N ε 1 0) :=
  model D.hg D.test he one_pos 0

theorem static_exists (he : |ε| ≤ 1) (u : U g) : ∃! y, D.Static ε y u :=
  (D.static_model he).steady_exists u

theorem static_eq : D.Static ε y u ↔ y = transfer D.hg u - ε • greenMap D.hg (Shape y) := by
  rw [Static,steady_iff_drift D.hg,drift_iff]
  change _ ↔ y = greenMap D.hg (inject D.hg u) - ε • greenMap D.hg (Shape y)
  rw [← map_smul,← map_sub,eq_comm,green_iff]
  rw [show y + ε • Shape y - inject D.hg u = y - (inject D.hg u - ε • Shape y) by abel]

end Datum
end HeatSelection.Switch
