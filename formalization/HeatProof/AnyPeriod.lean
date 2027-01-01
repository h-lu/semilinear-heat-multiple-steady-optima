module

public import HeatProof.RunningBarrier

/-!
# No periodic response has mean below the tied steady cost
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


def endpoint (x : H g) := 2*⟪basePrice D.test w.ε w.l,x⟫_ℝ-h.storage x

theorem endpoint_cont : Continuous h.endpoint :=
  (continuous_const.mul (continuous_const.inner continuous_id)).sub h.storage_cont

theorem path (hy : Heat (D.task w.ε w.β) T x u y) :
    (∫ t, h.charge (y t) (u t) ∂dt 0 T) ≤
      2*(cost (D.task w.ε w.β) T u y - HeatSelection.m (D.task w.ε w.β)*T)
        + h.endpoint (y T) - h.endpoint x := by
  have hi := h.trace_bound hy
  rw [integral_sub ((integrable_psi D.test hy.2.1 hy.2.2.1 w.β w.l).const_mul _)
    (h.charge_integrable hy),integral_const_mul] at hi
  rw [w.range.minimum]
  have hh : cost (D.task w.ε w.β) T u y - running (D.task w.ε w.β) 0 0*T =
      (∫ t, psi D.test w.β w.l (y t) (u t) ∂dt 0 T) -
        ⟪basePrice D.test w.ε w.l,y T-x⟫_ℝ := path_price D.test w.model w.ep hy
  rw [hh,inner_sub_right,endpoint,endpoint]
  linarith only [hi]

theorem loop (hy : Loop (D.task w.ε w.β) T u y) :
    (∫ t, h.charge (y t) (u t) ∂dt 0 T) ≤
      2*(cost (D.task w.ε w.β) T u y - HeatSelection.m (D.task w.ε w.β)*T) := by
  simpa only [hy.2.2,add_sub_cancel_right] using h.path hy.2.1

include h in
theorem mean : rho (D.task w.ε w.β) = HeatSelection.m (D.task w.ε w.β) := by
  apply w.model.rho_eq_iff.mpr
  intro T u y hy
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((integral_nonneg fun _ => h.charge_nn _ _).trans (h.loop hy)) two_pos)

theorem excess_charge (hy : Heat (D.task w.ε w.β) T x u y) :
    (∫ t, h.charge (y t) (u t) ∂dt 0 T) ≤
      2*excess (D.task w.ε w.β) T u y + h.endpoint (y T) - h.endpoint x := by
  rw [excess,h.mean]
  exact h.path hy

theorem piece {s t : ℝ} (hy : Heat (D.task w.ε w.β) T x u y) (hs : 0 ≤ s) (ht : t ≤ T) :
    m.coef*(∫ r, w.barrier (y r) ∂dt s t) ≤
      2*excess (D.task w.ε w.β) T u y + h.endpoint (y T) - h.endpoint x := by
  have hl := integral_mono_measure (dt_mono hs ht)
    (Eventually.of_forall fun _ => h.charge_nn _ _) (h.charge_integrable hy)
  apply le_trans _ (hl.trans (h.excess_charge hy))
  rw [← integral_const_mul]
  exact integral_mono
    ((((w.barrier_cont.comp_continuousOn hy.2.2.1).integrableOn_Icc.const_mul m.coef)).mono_measure
      (dt_mono hs ht))
    ((h.charge_integrable hy).mono_measure (dt_mono hs ht)) fun _ =>
      le_add_of_nonneg_left (sq_nonneg _)

end Datum.Bounds.Valid
end HeatSelection.Switch
