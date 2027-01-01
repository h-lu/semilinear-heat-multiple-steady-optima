module

public import HeatProof.DepartureCharge

/-!
# Strict cycle cost and the reverse score for the two wells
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


variable {x z : H g} {a c : ℝ} {W : H g → ℝ}

theorem nonnegative_charge (hx : HeatSelection.d (D.task w.ε w.β) x z = (c:EReal)) :
    0 ≤ 2*c + h.endpoint z - h.endpoint x := by
  obtain ⟨L,V,Y,hY,ht,hc⟩ := arrival_sequence hx.le
  have hl := (((Interpolation.mesh_tendsto.const_add c).const_mul 2).add
    (h.endpoint_cont.continuousAt.tendsto.comp ht)).sub_const (h.endpoint x)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards with n
  have hh := (integral_nonneg fun _ => h.charge_nn _ _).trans (h.excess_charge (hY n))
  simp only [Function.comp_apply]
  linarith only [hh,hc n]

theorem positive_charge (hx : HeatSelection.d (D.task w.ε w.β) 0 w.a = (c:EReal)) :
    escape m w ≤ 2*c + h.endpoint w.a - h.endpoint 0 := by
  obtain ⟨L,V,Y,hY,ht,hc⟩ := arrival_sequence hx.le
  have hl := (((Interpolation.mesh_tendsto.const_add c).const_mul 2).add
    (h.endpoint_cont.continuousAt.tendsto.comp ht)).sub_const (h.endpoint 0)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [ht.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr w.a_ne))] with n hh
  have he := h.escape_bound (hY n) hh.le
  simp only [Function.comp_apply]
  linarith only [he,hc n]

include h

theorem strict_cycle (ha : HeatSelection.d (D.task w.ε w.β) w.a 0 = (a:EReal))
    (hc : HeatSelection.d (D.task w.ε w.β) 0 w.a = (c:EReal)) : 0 < a + c := by
  linarith only [h.nonnegative_charge ha,
    (escape_pos (w := w) (m := m)).trans_le (h.positive_charge hc)]

theorem score_reverse (hl : ValueLimit (D.task w.ε w.β) W)
    (he : HeatSelection.d (D.task w.ε w.β) w.a 0 + e (D.task w.ε w.β) 0 =
      e (D.task w.ε w.β) w.a) :
    e (D.task w.ε w.β) 0 < HeatSelection.d (D.task w.ε w.β) 0 w.a +
      e (D.task w.ε w.β) w.a := by
  have ha : w.a ∈ critical (D.task w.ε w.β) := by rw [h.critical_eq]; simp
  have hz : 0 ∈ critical (D.task w.ε w.β) := by rw [h.critical_eq]; simp
  obtain ⟨a,ha'⟩ := w.model.price_finite hz w.a
  obtain ⟨c,hc'⟩ := w.model.price_finite ha 0
  rw [← he,ha',hc',hl.exit w.model hz,← EReal.coe_add,← EReal.coe_add,EReal.coe_lt_coe_iff]
  linarith only [h.strict_cycle ha' hc']

end Datum.Bounds.Valid
end HeatSelection.Switch
