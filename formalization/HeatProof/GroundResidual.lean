module

public import HeatProof.GroundSimple

/-!
# Resolvent control by the ground state form
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


variable {W : Op g} {c : ℝ}

namespace Ground
variable (h : Ground A W c)
include h


theorem resolvent_cost (hg : Allowed g) (x : H g) :
    ⟪greenMap hg (W x),W x⟫_ℝ ≤ ⟪x,W x⟫_ℝ := by
  let z := greenMap hg (W x)
  have h₁ := scalar hg h.pos h.floor h.diagonal h.graph (green_graph hg (W x))
  rw [sub_sub_cancel] at h₁
  have h₂ := h.quadratic (x-z)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    ← h.diagonal.symm x z,real_inner_comm z (W x)] at h₂
  change ⟪z,W x⟫_ℝ ≤ _
  change ⟪z,W z⟫_ℝ ≤ ⟪z,W x⟫_ℝ at h₁
  linarith only [h₁,h₂]

theorem residual (hg : Allowed g) (hd : Dirichlet x y) :
    ‖x-greenMap hg (W x)‖^2 ≤ ⟪x,x-y⟫_ℝ - ⟪x,W x⟫_ℝ := by
  let z := greenMap hg (W x)
  have hz : Dirichlet z (z-W x) := green_graph hg (W x)
  have h₁ := hd.symm_inner hz
  have h₂ := (hd.sub hz).energy hg
  rw [inner_sub_right,real_inner_comm z y] at h₁
  rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq] at h₂
  have h₃ : ⟪z,W x⟫_ℝ ≤ ⟪x,W x⟫_ℝ := h.resolvent_cost hg x
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  change ‖x-z‖^2 ≤ _
  nlinarith only [h₁,h₂,h₃,mul_nonneg (gap_pos hg).le (sq_nonneg ‖x-z‖),
    norm_sub_sq_real x z]

end Ground
end Picone
end HeatSelection.Switch
