module

public import HeatProof.CoreLimit

/-!
# Determination of the scale and the negative direction of every nonzero tie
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


def cubicCoeff (D : Datum g) := ⟪D.Y₂,D.P⟫_ℝ
def quarticCoeff (D : Datum g) := D.threshold * D.moment D.Y₂
def amplitude (D : Datum g) := D.cubicCoeff / D.quarticCoeff

theorem cubic_pos (D : Datum g) : 0 < D.cubicCoeff := by
  have h : ∀ᵐ ξ ∂dx g, 0 < ⟪D.Y₂ ξ,D.P ξ⟫_ℝ := by
    filter_upwards [D.Y₂_pos,D.P_pos] with ξ h₁ h₂
    rw [Real.inner_apply]
    exact mul_pos h₁ h₂
  rw [cubicCoeff,L2.inner_def]
  have hp := h.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) fun hz => ?_
  have hh := (integral_eq_zero_iff_of_nonneg_ae hp (L2.integrable_inner _ _)).mp hz.symm
  have : NeZero (dx g) := ⟨fun h => by simpa [h] using dx_pos D.hg⟩
  obtain ⟨_,h,e⟩ := (h.and hh).exists
  exact h.ne' e

theorem quartic_pos (D : Datum g) : 0 < D.quarticCoeff :=
  mul_pos D.threshold_pos (D.weighted_pos D.Y₂_pos D.Y₂_pos)

theorem amplitude_pos (D : Datum g) : 0 < D.amplitude := div_pos D.cubic_pos D.quartic_pos

theorem AxisLimit.fourth (h : AxisLimit w u) :
    Tendsto (fun n => (w n).l * ⟪(w n).J,D.mulN (w n).S⟫_ℝ) atTop (𝓝 D.quarticCoeff) :=
  h.small.level.mul (h.core.strong.inner ((D.mulN.continuous.tendsto _).comp h.second.strong))

theorem AxisLimit.minus (h : AxisLimit w u) : u = -D.first := by
  rcases D.orientation h.principal with hu|hu
  · have hi := h.core.strong.inner (𝕜 := ℝ) h.costate
    rw [hu] at hi
    obtain ⟨n,hn,hn'⟩ := ((h.fourth.eventually (lt_mem_nhds D.quartic_pos)).and
      (hi.eventually (lt_mem_nhds D.cubic_pos))).exists
    have e := (w n).factor
    exfalso
    exact (mul_pos (w n).d_pos hn).not_ge (e.le.trans (neg_nonpos.mpr
      (mul_pos (w n).ep hn').le))
  exact hu

theorem AxisLimit.a (h : AxisLimit w u) : UniformH (fun n => (w n).A) (-D.Y) := by
  have ha := h.uniform_state
  rw [h.minus,map_neg] at ha
  exact ha

theorem AxisLimit.r (h : AxisLimit w u) : UniformH (fun n => (w n).R) (-D.P) := by
  have ha := h.uniform_costate
  rw [h.minus,map_neg,back,map_neg,smul_neg,map_neg] at ha
  exact ha

theorem AxisLimit.third (h : AxisLimit w u) :
    Tendsto (fun n => -⟪(w n).J,(w n).R⟫_ℝ) atTop (𝓝 D.cubicCoeff) := by
  have hi := (h.core.strong.inner (𝕜 := ℝ) h.r.strong).neg
  rw [inner_neg_right,neg_neg] at hi
  exact hi

theorem AxisLimit.amplitude (h : AxisLimit w u) :
    Tendsto (fun n => (w n).d/(w n).ε) atTop (𝓝 D.amplitude) := by
  apply (h.third.div h.fourth D.quartic_pos.ne').congr'
  filter_upwards [h.fourth.eventually (lt_mem_nhds D.quartic_pos)] with n hn
  rw [Pi.div_apply,div_eq_div_iff hn.ne' (w n).ep.ne',neg_mul,mul_comm _ (w n).ε]
  exact (w n).factor.symm

end Datum
end HeatSelection.Switch
