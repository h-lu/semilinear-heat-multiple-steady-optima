module

public import HeatProof.CarlemanFlux

/-!
# The outer boundary term in the heat Carleman inequality
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman

variable {φ ψ w f d a b k : Space g → ℝ} {α τ : ℝ} {x : Space g} {i : Fin g.n}

theorem radial_wall (x : Space g) : radial (wall g) x = -2*‖x‖^2 :=
  radial_eq (fun i => by rw [partial_wall];rfl)

theorem cross_wall (w : Space g → ℝ) :
    cross (wall g) w x = -2 * radial w x :=
  cross_eq (fun i => by rw [partial_wall];rfl) w

theorem cross_wall_mul (h : ContDiff ℝ ∞ φ) :
    cross (wall g * φ) (wall g * φ) x =
      wall g x ^ 2 * cross φ φ x - 4*wall g x * φ x * radial φ x + 4*‖x‖^2*φ x^2 := by
  rw [cross_mul (wall_smooth g) h,cross_comm φ (wall g * φ),
    cross_mul (wall_smooth g) h,cross_wall,cross_wall,
    radial_mul (wall_smooth g) h,radial_wall]
  ring

def wallError (α τ : ℝ) (φ : Space g → ℝ) (x : Space g) :=
  4*slopeK α x*wall g x*(radial φ x)^2 -
  8*slopeK α x*‖x‖^2*φ x*radial φ x -
  2*slopeK α x*‖x‖^2*wall g x*cross φ φ x -
  2*shiftA α x*φ x*radial (wall g * φ) x +
  2*τ^2*slopeK α x*speed α x*wall g x*φ x^2*‖x‖^2 +
  wall g x*φ x^2*radial (shiftA α) x

theorem wallError_cont (α τ : ℝ) (h : ContDiff ℝ ∞ φ) :
    Continuous (wallError α τ φ) := by
  have hw := (wall_smooth g).continuous
  have hk := (slope_smooth g α).continuous
  have hd := (speed_smooth g α).continuous
  have ha := (shift_smooth g α).continuous
  have hw' : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
  have hr := (radial_smooth hw').continuous
  have hr' := (radial_smooth (shift_smooth g α)).continuous
  have hf := (radial_smooth h).continuous
  have hg := (cross_smooth h h).continuous
  have hc := h.continuous
  unfold wallError
  fun_prop

theorem flux_wall (α τ : ℝ) (h : ContDiff ℝ ∞ φ) :
    flux (outflow α τ (wall g * φ)) x = wall g x * wallError α τ φ x +
      8 * slopeK α x * (‖x‖^2 * φ x)^2 := by
  rw [outflow,flux_mixF,wallError]
  simp only [coeff,radialCoeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
    radial_mul (wall_smooth g) h,radial_wall,cross_wall_mul h]
  ring

theorem integrated_flux (hg : Allowed g) (hα : 0 < α) (τ : ℝ) (h : ContDiff ℝ ∞ φ) :
    0 ≤ ∫ x, divF (outflow α τ (wall g * φ)) x ∂dx g := by
  have hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
  refine div_nonneg hg (outflow_smooth _ _ hw) (wallError_cont α τ h) fun x => ?_
  rw [flux_wall α τ h]
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos (by norm_num)
    (slope_pos hα _)).le (sq_nonneg _))

end Carleman
end HeatSelection
