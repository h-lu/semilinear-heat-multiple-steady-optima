module

public import HeatProof.InnerHorizontal

/-!
# An inverse estimate including small negative energies away from turns
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u

theorem vertical_estimate (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) (hs : |s| ≤ h.extent)
    (he : |wellsProduct w q| ≤ 2*ratio m*|v|) :
    |h.energy (q,s)-h.energy (q,v)-D.inertia/2*(s^2-v^2)| ≤
      D.inertia/8*(|s|+|v|)*|s-v| := by
  let E (t : ℝ) := h.energy (q,t)-D.inertia/2*t^2
  let F (t : ℝ) := h.density (q,t)*(h.dynamics (q,t)).1-D.inertia*t
  have hd (t : ℝ) (ht : t ∈ uIcc v s) : HasDerivAt E (F t) t := by
    have hh := (h.energy_v hq (abs_between hv hs ht)).sub
      (((hasDerivAt_id' t).pow 2).const_mul (D.inertia/2))
    convert hh using 1
    norm_num
    ring
  rw [show h.energy (q,s)-h.energy (q,v)-D.inertia/2*(s^2-v^2) = E s-E v by unfold E;ring]
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) _ (convex_uIcc v s) left_mem_uIcc right_mem_uIcc
  intro t ht
  have hj : |t| ≤ |s|+|v| := abs_between (le_add_of_nonneg_left (abs_nonneg s))
    (le_add_of_nonneg_right (abs_nonneg v)) ht
  apply (u.force_close hq t).trans
  rw [show 4*D.inertia*η = D.inertia*(4*η) by ring,mul_assoc,div_eq_mul_inv,
    mul_assoc D.inertia]
  apply mul_le_mul_of_nonneg_left _ D.inertia_pos.le
  linarith only [mul_le_mul_of_nonneg_left he u.pos.le,
    mul_le_mul_of_nonneg_right u.shallow (abs_nonneg v),
    mul_le_mul_of_nonneg_left hj u.pos.le,
    mul_le_mul_of_nonneg_right u.small (add_nonneg (abs_nonneg s) (abs_nonneg v)),
    abs_nonneg s,abs_nonneg v]

theorem vertical_inverse (hq : |q| ≤ h.extent) (hv : |v| ≤ h.extent) (hs : |s| ≤ h.extent)
    (he : |wellsProduct w q| ≤ 2*ratio m*|v|) (ha : 0 ≤ s*v) :
    D.inertia/4*(|s|+|v|)*|s-v| ≤ |h.energy (q,s)-h.energy (q,v)| := by
  have hk : |s+v| = |s|+|v| := by
    rcases mul_nonneg_iff.mp ha with ⟨hu,hh⟩|⟨hu,hh⟩
    · rw [abs_of_nonneg hu,abs_of_nonneg hh,abs_of_nonneg (add_nonneg hu hh)]
    rw [abs_of_nonpos hu,abs_of_nonpos hh,abs_of_nonpos (add_nonpos hu hh),neg_add]
  have hh := u.vertical_estimate hq hv hs he
  have hi := (abs_abs_sub_abs_le_abs_sub _ _).trans hh
  rw [abs_mul,abs_of_pos (half_pos D.inertia_pos),sq_sub_sq,abs_mul,hk] at hi
  have hp := D.inertia_pos
  linarith only [abs_le.mp hi,show 0 ≤ D.inertia*(|s|+|v|)*|s-v| by positivity]


end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
