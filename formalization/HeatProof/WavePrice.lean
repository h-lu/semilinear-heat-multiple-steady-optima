module

public import HeatProof.InputDistance

/-!
# Lower cost bound for the two real phases at every frequency
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds.Valid
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b} (h : Valid m w)

variable {x : H g} {y : Path g} {u : Input g} {T : ℝ}


variable {c i j : U g} {ν r : ℝ}

theorem wave_one (hc : c = w.b ∨ c = 0) (ν : ℝ) (x : H g)
    (hr : 0 ≤ r) (hd : (2*(‖i‖+‖j‖))*r ≤ w.d) (t : ℝ) :
    r^2*‖wave ν i j t‖^2 ≤ inputFactor m w *
      h.charge x (affineInput c (wave ν i j) r t) := by
  have he : ‖affineInput c (wave ν i j) r t-c‖ = r*‖wave ν i j t‖ := by
    rw [affineInput,add_sub_cancel_left,norm_smul_of_nonneg hr]
  rw [← mul_pow,← he]
  apply h.perturb hc
  rw [he]
  linarith only [hd,mul_le_mul_of_nonneg_left (wave_bound ν i j t) hr]

variable {z : Path g}

include h in
theorem waves (hc : c = w.b ∨ c = 0)
    (hy : Loop (D.task w.ε w.β) T (affineInput c (wave ν i j) r) y)
    (hz : Loop (D.task w.ε w.β) T (affineInput c (wave ν j (-i)) r) z)
    (hr : 0 ≤ r) (hd : (2*(‖i‖+‖j‖))*r ≤ w.d) :
    T*(r^2*(‖i‖^2+‖j‖^2)) ≤ inputFactor m w *
      (2*(cost (D.task w.ε w.β) T (affineInput c (wave ν i j) r) y -
        HeatSelection.m (D.task w.ε w.β)*T) +
       2*(cost (D.task w.ε w.β) T (affineInput c (wave ν j (-i)) r) z -
        HeatSelection.m (D.task w.ε w.β)*T)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (h.loop hy) (h.loop hz))
    (inputFactor_pos (w := w) (m := m)).le)
  have ha := h.charge_integrable hy.2.1
  have hb := h.charge_integrable hz.2.1
  rw [← integral_add ha hb,← integral_const_mul,show T*(r^2*(‖i‖^2+‖j‖^2)) =
    ∫ _ : ℝ, r^2*(‖i‖^2+‖j‖^2) ∂dt 0 T by
    rw [integral_const,dt_univ hy.1.le,sub_zero,smul_eq_mul]]
  apply integral_mono (integrable_const _) ((ha.add hb).const_mul _)
  intro t
  have hq := wave_inner (ContinuousLinearMap.id ℝ (U g)) i j ν t
  simp only [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq] at hq
  simp only [Pi.add_apply,← hq,mul_add]
  exact add_le_add (h.wave_one hc ν (y t) hr hd t) (h.wave_one hc ν (z t) hr
    (by simpa only [norm_neg,add_comm ‖j‖] using hd) t)

end Datum.Bounds.Valid
end HeatSelection.Switch
