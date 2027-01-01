module

public import HeatProof.CarlemanWall

/-!
# The conjugated spatial operator on smooth Dirichlet functions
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

theorem lap_of_radial (hd : ContDiff ℝ ∞ d) (hw : ∀ i, partialAt i w = d * coord i) :
    lap w x = (g.n:ℝ) * d x + radial d x := by
  simp only [lap,Finset.sum_apply,hw,partial_mul hd (coord_smooth _),Pi.add_apply,
    Pi.mul_apply,partial_coord,ite_true,mul_one,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem radial_weight (α τ : ℝ) (x : Space g) :
    radial (weight α τ) x = -τ*weight α τ x*slopeK α x*‖x‖^2 :=
  radial_eq (partial_weight α τ)

theorem lap_weight (α τ : ℝ) (x : Space g) :
    lap (weight α τ) x =
    weight α τ x * (τ * (shiftA α x-3*slopeK α x) + τ^2 * speed α x) := by
  have hm := weight_smooth g α τ
  have hk := slope_smooth g α
  have h₁ : ContDiff ℝ ∞ (weight α τ * slopeK α) := hm.mul hk
  have h₂ : ContDiff ℝ ∞ ((-τ) • (weight α τ * slopeK α)) := contDiff_const.smul h₁
  rw [lap_of_radial h₂ (by
      intro i;funext y;rw [partial_weight,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
        Pi.mul_apply,← mul_assoc]),
    radial_smul h₁,radial_mul hm hk,radial_weight,radial_slope]
  simp only [shiftA,speed,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,radiusSq,smul_eq_mul]
  ring

theorem conjugate (α τ : ℝ) (hu : ContDiff ℝ ∞ φ) :
    symPart α τ (weight α τ * φ : Space g → ℝ) x + τ * skewPart α (weight α τ * φ : Space g → ℝ) x =
    weight α τ x * (-lap φ x) + 3*τ*slopeK α x*(weight α τ * φ : Space g → ℝ) x := by
  have hm := weight_smooth g α τ
  rw [symPart,skewPart,lap_mul hm hu,lap_weight,cross_eq (partial_weight α τ),
    radial_mul hm hu,radial_weight]
  simp only [speed,radiusSq,Pi.mul_apply]
  ring

theorem gain_cont (g : Geometry) (α : ℝ) : Continuous (@gain g α) :=
  ((continuous_const.mul (continuous_id.norm.pow 2)).sub continuous_const).mul
    (slope_smooth g α).continuous |>.mul (speed_smooth g α).continuous

def coeffV (α τ : ℝ) (x : Space g) := τ^2*gain α x - lap (shiftA α) x

theorem coeffV_cont (g : Geometry) (α τ : ℝ) : Continuous (@coeffV g α τ) :=
  (continuous_const.mul (gain_cont g α)).sub (lap_smooth (shift_smooth g α)).continuous

theorem carleman_point (hα : 0 < α) (hτ : 0 ≤ τ) (hu : ContDiff ℝ ∞ φ) (v : ℝ) :
    let w := weight α τ * φ
    let V := weight α τ x * v
    τ*divF (outflow α τ w) x + τ*coeffV α τ x*(w x)^2 + 2*V * symPart α τ w x ≤
      (weight α τ x * (v-lap φ x) + 3*τ*slopeK α x*w x)^2 := by
  intro w V
  have hw : ContDiff ℝ ∞ w := (weight_smooth g α τ).mul hu
  have h₁ := spatial_identity (x := x) α τ hw
  have h₂ := conjugate (x := x) α τ hu
  have h₃ : weight α τ x * (v-lap φ x) + 3*τ*slopeK α x*w x =
      symPart α τ w x + (V + τ*skewPart α w x) := by
    unfold V w
    linarith only [h₂]
  rw [h₃]
  have hk := slope_pos hα x
  unfold coeffV
  linarith only [congrArg (fun r : ℝ => τ*r) h₁,sq_nonneg (symPart α τ w x),
    sq_nonneg (V+τ*skewPart α w x),
    mul_nonneg (mul_nonneg hτ hk.le) (cross_nonneg w x),
    mul_nonneg (mul_nonneg (mul_nonneg hτ hα.le) hk.le) (sq_nonneg (radial w x))]

end Carleman
end HeatSelection
