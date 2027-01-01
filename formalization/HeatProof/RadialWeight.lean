module

public import HeatProof.WeightedFlux

/-!
# A smooth strictly decreasing radial weight for the concentric balls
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

def radiusSq (x : Space g) := ‖x‖^2

theorem radius_smooth (g : Geometry) : ContDiff ℝ ∞ (@radiusSq g) := contDiff_id.norm_sq ℝ
theorem partial_radius (i : Fin g.n) : partialAt i radiusSq x = 2*coord i x := by
  unfold radiusSq
  simp [partialAt,fderiv_norm_sq_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    coord,two_smul,two_mul]

theorem radial_radius (x : Space g) : radial radiusSq x = 2*‖x‖^2 := by
  simp only [radial,flux,grad,partial_radius,← rad_sq x,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def profile (α : ℝ) : Space g → ℝ := Real.exp ∘ ((-α) • radiusSq)
def slopeK (α : ℝ) : Space g → ℝ := (2*α) • profile α
def speed (α : ℝ) : Space g → ℝ := radiusSq * (slopeK α * slopeK α)
def shiftA (α : ℝ) : Space g → ℝ :=
  ((fun _ : Space g => 3-(g.n:ℝ)) + (2*α) • radiusSq) * slopeK α
def weight (α τ : ℝ) : Space g → ℝ := Real.exp ∘ (τ • profile α)

theorem profile_smooth (g : Geometry) (α : ℝ) : ContDiff ℝ ∞ (@profile g α) :=
  (contDiff_const.smul (radius_smooth g)).exp
theorem slope_smooth (g : Geometry) (α : ℝ) : ContDiff ℝ ∞ (@slopeK g α) :=
  contDiff_const.smul (profile_smooth g α)
theorem speed_smooth (g : Geometry) (α : ℝ) : ContDiff ℝ ∞ (@speed g α) :=
  (radius_smooth g).mul ((slope_smooth g α).mul (slope_smooth g α))
theorem shift_smooth (g : Geometry) (α : ℝ) : ContDiff ℝ ∞ (@shiftA g α) :=
  (contDiff_const.add (contDiff_const.smul (radius_smooth g))).mul (slope_smooth g α)
theorem weight_smooth (g : Geometry) (α τ : ℝ) : ContDiff ℝ ∞ (@weight g α τ) :=
  (contDiff_const.smul (profile_smooth g α)).exp

theorem slope_pos (hα : 0 < α) (x : Space g) : 0 < slopeK α x :=
  mul_pos (mul_pos two_pos hα) (Real.exp_pos _)

theorem partial_exp_smul (h : ContDiff ℝ ∞ w) (c : ℝ) (i : Fin g.n) :
    partialAt i (Real.exp ∘ (c • w)) x = Real.exp (c*w x) * (c * partialAt i w x) := by
  rw [partial_chain (φ := c • w) (contDiff_const.smul h) Real.differentiable_exp,
    Real.deriv_exp,partial_smul h]
  rfl

theorem partial_profile (α : ℝ) (i : Fin g.n) :
    partialAt i (profile α) x = -slopeK α x * coord i x := by
  rw [profile,partial_exp_smul (radius_smooth _),partial_radius]
  change _ = -(2*α*Real.exp (-α*radiusSq x)) * _
  ring

theorem partial_slope (α : ℝ) (i : Fin g.n) :
    partialAt i (slopeK α) x = -2*α*slopeK α x * coord i x := by
  conv_lhs => rw [slopeK]
  rw [partial_smul (profile_smooth _ _),Pi.smul_apply,smul_eq_mul,partial_profile]
  ring

theorem partial_weight (α τ : ℝ) (i : Fin g.n) :
    partialAt i (weight α τ) x = -τ*weight α τ x*slopeK α x*coord i x := by
  rw [weight,partial_exp_smul (profile_smooth _ _),partial_profile,Function.comp_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem radial_eq (h : ∀ i, partialAt i f x = τ * coord i x) : radial f x = τ*‖x‖^2 := by
  rw [← rad_sq]
  simp only [radial,flux,grad,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cross_eq (h : ∀ i, partialAt i f x = τ * coord i x) (w : Space g → ℝ) :
    cross f w x = τ * radial w x := by
  simp only [cross,h,radial,flux,grad,Finset.mul_sum,mul_assoc]

theorem radial_slope (α : ℝ) (x : Space g) :
    radial (slopeK α) x = -2*α*slopeK α x * ‖x‖^2 :=
  radial_eq (partial_slope α)

theorem radial_speed (α : ℝ) (x : Space g) :
    radial (speed α) x = (2-4*α*‖x‖^2) * speed α x := by
  have hk := slope_smooth g α
  rw [speed,radial_mul (f := slopeK α * slopeK α) (radius_smooth g) (hk.mul hk),radial_mul hk hk,radial_slope,radial_radius]
  simp only [radiusSq,Pi.mul_apply]
  ring

end Carleman
end HeatSelection
