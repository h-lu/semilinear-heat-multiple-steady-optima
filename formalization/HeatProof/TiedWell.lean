module

public import HeatProof.Tuned

/-!
# Equations and bounds at every nonzero stationary minimizer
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


def d := ‖w.b‖
def l := D.level w.ε w.β
def r := basePrice D.test w.ε w.l - w.p

theorem d_pos : 0 < w.d := norm_pos_iff.mpr w.ne
theorem l_pos : 0 < w.l := w.range.level_pos
theorem l_lt : w.l < D.threshold := w.range.level_lt
theorem ep : 0 < w.ε := w.range.ep
theorem bp : 0 < w.β := w.range.bp
theorem state : D.Static w.ε w.a w.b := w.triple.1.1
theorem a_ne : w.a ≠ 0 := by
  intro h
  have he := w.triple.1.1
  rw [h] at he
  exact w.ne (he.input_unique (Steady.zero (w.range.model w.l)) D.hg)

theorem tie : w.d^2 + w.β*‖observe g w.a‖^2 = w.l*D.readout w.a :=
  (w.range.opt_iff.mp w.triple.1).2

theorem feedback : cut (du_le_dx D.hg) w.r = w.b := by
  rw [r,map_sub,base_input D.test D.hg,zero_sub]
  have hp : Model (D.task w.ε w.β) := w.range.model _
  exact (steady_stationary hp w.triple.1 w.triple.2.1).symm

theorem d_bound : w.d ≤ D.threshold*(2*‖bump D.test‖*size g) :=
  w.range.control_bound w.state (w.tie.le.trans
    (mul_le_mul_of_nonneg_right w.l_lt.le (D.readout_nn _))) D.threshold_pos.le

theorem bounded : BoundedBy w.a (size g * w.d) := D.stat_sup w.range.modulus w.state

theorem norm_le : ‖w.a‖ ≤ size g * w.d := D.stat_norm w.range.modulus w.state

theorem sandwich : 1 ≤ w.l * (D.gain + w.ε*loss g ‖D.mulN‖*w.d) :=
  w.range.separate w.state w.tie.le w.l_pos.le w.ne

theorem state_graph :
    Dirichlet w.a (w.a + w.ε • Shape w.a - inject D.hg w.b) :=
  drift_iff.mp ((steady_iff_drift D.hg).mp
    (show Steady (D.task w.ε w.β) w.a w.b from w.triple.1.1))

end Datum.Well
end HeatSelection.Switch
