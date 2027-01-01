module

public import HeatProof.ProjectedCurvature

/-!
# Both positive real rates have the same leading coefficient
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
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


def Well.tuning (w : D.Well) : Tuning g := ⟨w.l,w.a,w.rate true,w.rate false⟩

def speed (D : Datum g) := Real.sqrt (D.quarticCoeff/D.inertia)

theorem speed_pos (D : Datum g) : 0 < D.speed :=
  Real.sqrt_pos.mpr (div_pos D.quartic_pos D.inertia_pos)

namespace AxisLimit
variable (h : AxisLimit w u)
include h

theorem rate_ratio (i : Bool) :
    Tendsto (fun n => (w n).rate i / (w n).d) atTop (𝓝 D.speed) := by
  have hc := curvature_limit (h.frame_limit i) tendsto_const_nhds (h.rate_small i)
  apply ((h.scalar_limit i).div hc D.inertia_pos.ne').sqrt.congr'
  filter_upwards [h.roots i] with n hr
  have hc' := (half_pos D.inertia_pos).trans_le hr.lower
  rw [Pi.div_apply,hr.scalar,mul_div_right_comm, mul_div_cancel_right₀ _ hc'.ne',
    ← div_pow,Real.sqrt_sq (div_pos hr.pos (w n).d_pos).le]

theorem third_limit : Tendsto (fun n => share (w n).tuning 2) atTop (𝓝 (1/3:ℝ)) := by
  have hz := h.rate_ratio false
  have ha := h.rate_ratio true
  have hp := D.speed_pos
  have he := hz.div (hz.add (ha.const_mul 2)) (by positivity)
  rw [show D.speed / (D.speed + 2 * D.speed) = 1/3 by field_simp;ring] at he
  apply he.congr'
  filter_upwards with n
  simp only [Pi.div_apply,share,Well.tuning,Nat.cast_ofNat]
  rw [← mul_div_assoc,← add_div,div_div_div_cancel_right₀ (w n).d_pos.ne']

end AxisLimit

theorem share_small (D : Datum g) {η : ℝ} (hη : 0 < η) :
    ForSmall (D := D) (fun w => |share w.tuning 2 - (1:ℝ)/3| < η) :=
  forSmall fun _ h => (Metric.tendsto_nhds.mp h.third_limit η hη).mono
    fun _ he => by rwa [Real.dist_eq] at he

end Datum
end HeatSelection.Switch
