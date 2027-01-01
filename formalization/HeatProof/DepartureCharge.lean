module

public import HeatProof.Departure

/-!
# An open path from zero to the other well pays a strictly positive charge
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


variable {T : ℝ} {y : Path g} {u : Input g}

def escape (m : Margin b) (w : D.Well) := (‖w.a‖/2)^2*HeatSelection.gap g/inputFactor m w

theorem escape_pos : 0 < escape m w :=
  div_pos (mul_pos (sq_pos_of_pos (half_pos (norm_pos_iff.mpr w.a_ne)))
    (HeatSelection.gap_pos D.hg)) inputFactor_pos

theorem escape_bound (hy : Heat (D.task w.ε w.β) T 0 u y) (ht : ‖w.a‖/2 ≤ ‖y T‖) :
    escape m w ≤ 2*excess (D.task w.ε w.β) T u y + h.endpoint (y T) - h.endpoint 0 := by
  have hz : ‖y 0‖ ≤ ‖w.a‖/2 := by rw [hy.2.2.2.1,norm_zero]; positivity
  obtain ⟨s,hs,he,hlo⟩ := first_level hy.1 hy.2.2.1.norm hz ht
  have h₁ := hy.dissipation ((Steady.zero w.model).heat D.hg hy.1) w.model hs
  simp only [sub_zero,he,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at h₁
  have hg := HeatSelection.gap_pos D.hg
  have hl : (‖w.a‖/2)^2*HeatSelection.gap g ≤ (∫ r, ‖u r‖^2 ∂dt 0 s) := by
    apply (le_div_iff₀ hg).mp
    exact (le_add_of_nonneg_right (mul_nonneg hg.le
      (integral_nonneg (fun _ => sq_nonneg _)))).trans h₁
  have hu := integral_mono_ae ((norm_sq_integrable hy.2.1).mono_measure (dt_mono le_rfl hs.2))
    (((h.charge_integrable hy).mono_measure (dt_mono le_rfl hs.2)).const_mul (inputFactor m w))
    ((dt_ae_closed 0 s).mono fun r hr => h.zero_input (hlo r hr) (u r))
  rw [integral_const_mul] at hu
  have hb := integral_mono_measure (dt_mono le_rfl hs.2)
    (Eventually.of_forall fun _ => h.charge_nn _ _) (h.charge_integrable hy)
  exact (div_le_iff₀' inputFactor_pos).mpr
    ((hl.trans hu).trans (mul_le_mul_of_nonneg_left (hb.trans (h.excess_charge hy)) inputFactor_pos.le))

end Datum.Bounds.Valid
end HeatSelection.Switch
