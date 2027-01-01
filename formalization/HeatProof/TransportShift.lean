module

public import HeatProof.MatchingSpeed

/-!
# Propagation of the translated comparison by the complete flow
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}

namespace Sample
variable (u : Sample m d a δ τ θ)

variable {U : ℕ → Sample m d a δ τ θ} {σ : ℕ → ℕ}

variable {η c : ℝ}


def mismatch := u.z*|u.h.energy u.x-u.h.energy u.y|

theorem mismatch_nn : 0 ≤ u.mismatch := mul_nonneg u.pos.le (abs_nonneg _)

theorem move (f : u.h.Flat η) (x : Spectral.Phase) (hs : |s| ≤ 1) :
    ‖u.h.flight x s-x‖ ≤ 2*growth d δ 1*‖x‖*|s| := by
  have hi (r) (hr : r ∈ uIcc 0 s) :
      ‖u.h.dynamics (u.h.flight x r)‖ ≤ 2*growth d δ 1*‖x‖ := by
    rw [mul_assoc]
    exact (f.dynamics_le _).trans (mul_le_mul_of_nonneg_left
      (u.flow_size _ (abs_between (by norm_num) hs hr)) two_pos.le)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (u.h.flight_deriv x r).hasDerivWithinAt)
    hi (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
  rwa [flight_zero,sub_zero,Real.norm_eq_abs] at he

theorem transport (f : u.h.Flat η) (hc : 0 < c) (hs : |s| ≤ 1)
    (hz : u.shifted c s) (ht : |t| ≤ M) :
    ‖u.Z t‖ ≤ 2*growth d δ 1/c*‖u.h.flight u.x t‖ +
      growth d δ M/(D.inertia/4*c)*u.mismatch := by
  have hp := gain d u.h.planeLift.pos 1
  have hn := gain d u.h.planeLift.pos M
  have hi := D.inertia_pos
  have h₁ : u.z*|s| ≤ 1/c := by
    rw [le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hz.1 u.pos.le,u.second]
  have h₂ : u.z*‖u.h.flight u.x s-u.y‖ ≤ u.mismatch/(D.inertia/4*c) := by
    rw [le_div_iff₀ (by positivity),mismatch]
    linarith only [mul_le_mul_of_nonneg_left hz.2 u.pos.le]
  have h₃ := u.move f (u.h.flight u.x t) hs
  rw [flight_add,add_comm t s,← flight_add,norm_sub_rev] at h₃
  have h₄ := u.flow_bound (u.h.flight u.x s) u.y ht
  rw [Z_norm]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub
    (u.h.flight u.x t) (u.h.flight (u.h.flight u.x s) t) (u.h.flight u.y t)).trans
    (add_le_add h₃ h₄)) u.pos.le).trans
  rw [div_eq_mul_one_div (2*_ : ℝ),div_mul_eq_mul_div,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*growth d δ 1*‖u.h.flight u.x t‖
    by positivity),mul_le_mul_of_nonneg_left h₂ hn]

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
