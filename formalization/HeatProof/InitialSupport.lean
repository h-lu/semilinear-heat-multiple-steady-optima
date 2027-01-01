module

public import HeatProof.CorrectionBend

/-!
# Uniqueness of the initial adjoint for calibrated arcs in the data ball
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


variable {W : H g → ℝ} {p q : H g} {L R : ℝ}
include h

theorem support_unique (hl : ValueLimit w.task W) (hr : R < K) (hu : BoundedBy u R)
    (hp : BoundedBy p A) (hq : BoundedBy q A)
    (h₁ : SupportsAt W K u p L) (h₂ : SupportsAt W K u q L) : p = q := by
  obtain ⟨M,hm⟩ := h.correction_bend hl
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (h₀.mul_const (A+A)).const_add R
  rw [zero_mul,add_zero] at ht
  have he : ‖q-p‖^2 ≤ 0 := by
    have hi := h₀.mul_const ((M+2*L)*‖q-p‖^2)
    rw [zero_mul] at hi
    apply ge_of_tendsto hi
    filter_upwards [ht.eventually_le_const hr,self_mem_nhdsWithin] with t hb hpos
    have h' : 0 < t := hpos
    let v := t • (q-p)
    have hv := scale_bounded (hq.sub hp) t
    rw [Real.norm_eq_abs,abs_of_pos h'] at hv
    have hw := scale_bounded (hp.sub hq) t
    rw [Real.norm_eq_abs,abs_of_pos h',← neg_sub q p,smul_neg] at hw
    have hx : BoundedBy (u+v) K := by
      rw [← sub_neg_eq_add]
      exact (hu.sub hw).mono hb
    have hy : BoundedBy (u-v) K := (hu.sub hv).mono hb
    have ha := h₁ _ hx
    have hc := h₂ _ hy
    rw [add_sub_cancel_left] at ha
    rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,norm_neg] at hc
    have hd : ⟪q-p,v⟫_ℝ ≤ (M+2*L)*‖v‖^2 := by
      rw [inner_sub_left]
      linarith only [ha,hc,hm u v (hu.mono hr.le) hx hy]
    rw [show v = _ from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,
      norm_smul_of_nonneg h'.le] at hd
    apply (mul_le_mul_iff_right₀ h').mp
    linarith only [hd]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm he (sq_nonneg _))))).symm

end Prepared

end Settings

end Datum
end HeatSelection.Switch
