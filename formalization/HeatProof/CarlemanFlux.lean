module

public import HeatProof.RadialWeight

/-!
# Divergence identity for the spatial part of the heat weight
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

def coeff (α : ℝ) (w : Space g → ℝ) :=
  (4:ℝ) • (slopeK α * radial w) + (-2:ℝ) • (shiftA α * w)

def radialCoeff (α τ : ℝ) (w : Space g → ℝ) :=
  (-2:ℝ) • (slopeK α * cross w w) + (2*τ^2) • ((slopeK α * speed α) * (w*w))

def outflow (α τ : ℝ) (w : Space g → ℝ) :=
  mixF (coeff α w) w (radialCoeff α τ w) (w*w) (shiftA α)

theorem coeff_smooth (α : ℝ) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (coeff α w) :=
  (contDiff_const.smul ((slope_smooth g α).mul (radial_smooth hw))).add
    (contDiff_const.smul ((shift_smooth g α).mul hw))

theorem radialCoeff_smooth (α τ : ℝ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (radialCoeff α τ w) :=
  (contDiff_const.smul ((slope_smooth g α).mul (cross_smooth hw hw))).add
    (contDiff_const.smul (((slope_smooth g α).mul (speed_smooth g α)).mul (hw.mul hw)))

theorem outflow_smooth (α τ : ℝ) (hw : ContDiff ℝ ∞ w) (i : Fin g.n) :
    ContDiff ℝ ∞ (outflow α τ w i) :=
  mixF_smooth (coeff_smooth α hw) hw (radialCoeff_smooth α τ hw) (hw.mul hw)
    (shift_smooth g α) i

theorem cross_coeff (α : ℝ) (hw : ContDiff ℝ ∞ w) :
    cross (coeff α w) w x =
      4*(slopeK α x * cross (radial w) w x - 2*α*slopeK α x*(radial w x)^2) -
      2*(shiftA α x * cross w w x + w x * cross (shiftA α) w x) := by
  have hk := slope_smooth g α
  have ha := shift_smooth g α
  have h₁ : ContDiff ℝ ∞ (slopeK α * radial w) := hk.mul (radial_smooth hw)
  have h₂ : ContDiff ℝ ∞ (shiftA α * w) := ha.mul hw
  rw [coeff,cross_add (f := (4:ℝ) • (slopeK α * radial w)) (w := (-2:ℝ) • (shiftA α * w))
    (contDiff_const.smul h₁) (contDiff_const.smul h₂),cross_smul h₁,cross_smul h₂,
    cross_mul hk (radial_smooth hw),cross_mul ha hw,cross_eq (partial_slope α)]
  ring

theorem radial_coeff (α τ : ℝ) (hw : ContDiff ℝ ∞ w) :
    radial (radialCoeff α τ w) x =
      -2*(slopeK α x * radial (cross w w) x -
        2*α*slopeK α x*‖x‖^2*cross w w x) +
      2*τ^2*slopeK α x * speed α x *
        (2*w x*radial w x + (2-6*α*‖x‖^2)*w x^2) := by
  have hk := slope_smooth g α
  have hd := speed_smooth g α
  have hd' : ContDiff ℝ ∞ (slopeK α * speed α) := hk.mul hd
  have h₁ : ContDiff ℝ ∞ (slopeK α * cross w w) := hk.mul (cross_smooth hw hw)
  have h₂ : ContDiff ℝ ∞ ((slopeK α * speed α) * (w*w)) := hd'.mul (hw.mul hw)
  rw [radialCoeff,radial_add (f := (-2:ℝ) • (slopeK α * cross w w))
    (w := (2*τ^2) • ((slopeK α * speed α) * (w*w))) (contDiff_const.smul h₁)
    (contDiff_const.smul h₂),radial_smul h₁,radial_smul h₂,
    radial_mul hk (cross_smooth hw hw),radial_mul (f := w*w) hd' (hw.mul hw),
    radial_mul hk hd,radial_mul hw hw,radial_slope,radial_speed]
  simp only [Pi.mul_apply]
  ring

def symPart (α τ : ℝ) (w : Space g → ℝ) (x : Space g) :=
  -lap w x - τ^2 * speed α x * w x
def skewPart (α : ℝ) (w : Space g → ℝ) (x : Space g) :=
  -2 * slopeK α x * radial w x + shiftA α x * w x

def gain (α : ℝ) (x : Space g) := (8*α*‖x‖^2-10) * slopeK α x * speed α x

theorem spatial_identity (α τ : ℝ) (hw : ContDiff ℝ ∞ w) :
    2 * symPart α τ w x * skewPart α w x =
      divF (outflow α τ w) x + 2*slopeK α x*cross w w x +
        8*α*slopeK α x*(radial w x)^2 +
        (τ^2*gain α x - lap (shiftA α) x)*w x^2 := by
  rw [outflow,div_mixF (d := w*w) (coeff_smooth _ hw) hw (radialCoeff_smooth _ _ hw)
      (hw.mul hw) (shift_smooth _ _),cross_coeff _ hw,radial_coeff _ _ hw,
    cross_mul hw hw,cross_comm w (shiftA α)]
  have he := congrArg (fun z : ℝ => 2*slopeK α x*z) (cross_radial (x := x) hw)
  have hA : shiftA α x = (3-(g.n:ℝ)+2*α*‖x‖^2)*slopeK α x := rfl
  simp only [symPart,skewPart,gain,coeff,radialCoeff,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,
    smul_eq_mul,hA]
  linarith only [he]

end Carleman
end HeatSelection
