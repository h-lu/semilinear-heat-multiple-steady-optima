module

public import HeatProof.ExactlyTwo

/-!
# Continuity and time integrability of the calibrated cost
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


theorem model : Model (D.task w.ε w.β) := w.range.model _

theorem coord_cont : Continuous w.coord :=
  (continuous_id.inner (𝕜 := ℝ) (continuous_const (y := w.A))).div_const _

theorem off_cont : Continuous w.off := continuous_id.sub (w.coord_cont.smul continuous_const)

theorem land_cont : Continuous w.land := by unfold land; fun_prop

theorem barrier_cont : Continuous w.barrier :=
  (w.land_cont.comp w.coord_cont).add (w.off_cont.norm.pow 2)

end Datum.Well

namespace Datum.Bounds.Valid
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b} (h : Valid m w)
variable {x : H g} {y : Path g} {u : Input g} {T : ℝ}

def storage (x : H g) := ⟪h.fits.Q x,x⟫_ℝ

def charge (x : H g) (u : U g) := ‖u-h.fits.feedback x‖^2 + m.coef*w.barrier x

theorem storage_cont : Continuous h.storage := h.fits.Q.continuous.inner continuous_id

theorem feedback_cont : Continuous h.fits.feedback :=
  (cut (du_le_dx D.hg)).continuous.comp h.fits.Q.continuous

theorem charge_nn (x : H g) (u : U g) : 0 ≤ h.charge x u :=
  add_nonneg (sq_nonneg _) (mul_nonneg m.coef_pos.le (w.barrier_nn _))

theorem charge_integrable (hy : Heat (D.task w.ε w.β) T x u y) :
    Integrable (fun t => h.charge (y t) (u t)) (dt 0 T) :=
  (norm_sq_integrable (hy.2.1.sub
    (dt_memLp (h.feedback_cont.comp_continuousOn hy.2.2.1) 2))).add
      ((w.barrier_cont.comp_continuousOn hy.2.2.1).integrableOn_Icc.const_mul m.coef)

theorem trace_bound (hy : Heat (D.task w.ε w.β) T x u y) :
    h.storage (y T)-h.storage x ≤
      ∫ t, 2*psi D.test w.β w.l (y t) (u t)-h.charge (y t) (u t) ∂dt 0 T := by
  have hi := (integrable_psi D.test hy.2.1 hy.2.2.1 w.β w.l).const_mul (2:ℝ)
  have hj := hi.sub' (h.charge_integrable hy)
  have hs := h.storage_cont.comp_continuousOn hy.2.2.1
  have he := closed_trace_bound hs hj hy.1 (by
    intro a ha ht
    obtain ⟨v,hv,hm,hd⟩ := (hy.balance D.hg ha ht le_rfl).drift
    have h₁ := dt_memLp (hv.continuous ht.le) 2
    have h₂ := (dt_inner_integrable (h.fits.Q.comp_memLp' h₁) hm).add
      (dt_inner_integrable (h.fits.Q.comp_memLp' hm) h₁)
    change h.storage (y T)-h.storage (y a) ≤ _
    unfold storage
    rw [← (hv.map h.fits.Q).inner_integral hv ht.le]
    apply integral_mono_ae h₂ (hj.mono_measure (dt_mono ha.le le_rfl))
    filter_upwards [hd] with t ht'
    have hn := h.bound (x := y t) (u := u t) (f := v t) ht'
    simp only [Pi.add_apply,Function.comp_apply,charge]
    rw [h.fits.diagQ.symm (v t),real_inner_comm (h.fits.Q (y t)) (v t)]
    linarith only [hn])
  simpa only [Function.comp_apply,hy.2.2.2.1] using he

end Datum.Bounds.Valid
end HeatSelection.Switch
