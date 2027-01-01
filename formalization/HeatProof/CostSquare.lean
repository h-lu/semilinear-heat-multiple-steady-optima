module

public import HeatProof.LossIntegral

/-!
# Completion of the control square in the PDE objective
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}

namespace Fits
variable (h : b.Fits w)


def feedback (x : H g) : U g := cut (du_le_dx D.hg) (h.Q x)

theorem feedback_a : h.feedback w.a = w.b := by rw [feedback,h.recover,w.feedback]
theorem feedback_zero : h.feedback 0 = 0 := by rw [feedback,map_zero,map_zero]

theorem completed (x : H g) :
    ⟪x,h.M x⟫_ℝ + ⟪h.Q x,h.W x⟫_ℝ = w.loss x + ‖h.feedback x‖^2 -
      w.β * ‖observe g x‖^2 + w.l*D.readout x - 2*w.ε*⟪h.Q x,Shape x⟫_ℝ := by
  simp only [M,W,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    inner_sub_right,real_inner_smul_right,h.loss_eq,feedback,inside_inner,outside_inner]
  rw [← (multSlope_ae _).symm,real_inner_comm (h.Q x) (multSlope _ _)]
  ring

variable {x f : H g} {u : U g} {h : b.Fits w}

theorem Stable.completion (hs : h.Stable)
    (hd : Drift (D.task w.ε w.β) x (inject D.hg u - f)) :
    ‖u-h.feedback x‖^2 + lateral b * ‖w.off x‖^2 + w.loss x ≤
      2*psi D.test w.β w.l x u - 2*⟪h.Q x,f⟫_ℝ := by
  have hy := drift_iff.mp (show Drift (family g D.N w.ε w.β w.l) x _ from hd)
  have hh := hs.lower hy
  rw [h.completed,inner_sub_right,inner_sub_right,inner_add_right,real_inner_smul_right,
    inner_sub_right,real_inner_comm (inject _ _),inject_inner] at hh
  rw [norm_sub_sq_real,D.psi_eq]
  unfold feedback at *
  linarith only [hh]

end Fits
end Datum.Bounds
end HeatSelection.Switch
