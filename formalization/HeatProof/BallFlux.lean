module

public import HeatProof.TimeUnique

/-!
# Divergence inequality for the outer sphere of the controlled ball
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

abbrev VField (g : Geometry) := Fin g.n → Space g → ℝ

def divF (F : VField g) (x : Space g) := ∑ i, partialAt i (F i) x
def flux (F : VField g) (x : Space g) := ∑ i, coord i x * F i x

theorem cont_div {F : VField g} (h : ∀ i, ContDiff ℝ ∞ (F i)) :
    Continuous (divF F) :=
  continuous_finsetSum _ fun i _ => (smooth_partial (h i) i).continuous

theorem div_nonneg (hg : Allowed g) {F : VField g} (h : ∀ i, ContDiff ℝ ∞ (F i))
    (hb : Continuous b) (he : ∀ x, wall g x * b x ≤ flux F x) :
    0 ≤ ∫ x, divF F x ∂dx g := by
  have hl := inside_integral_limit hg (cont_div h)
  have hm := slope_integral_limit hg (show Continuous (fun x => 2*b x) from continuous_const.mul hb)
  refine le_of_tendsto_of_tendsto' hm hl fun n => ?_
  have hi := inside_test hg n
  have hc (i : Fin g.n) : Continuous (fun x => -(partialAt i (inside g n) x * F i x)) :=
    ((smooth_partial hi.1 i).continuous.mul (h i).continuous).neg
  simp only [divF,Finset.mul_sum]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => continuous_integrable_dx
      (hi.1.continuous.mul (smooth_partial (h i) i).continuous)
  simp_rw [fun i => hi.integrationByParts (h i) i,← integral_neg]
  rw [← integral_finsetSum _ (fun i _ => continuous_integrable_dx (hc i))]
  apply integral_mono (continuous_integrable_dx
    (((slope_continuous g n).mul (wall_smooth g).continuous).mul (continuous_const.mul hb)))
    (continuous_integrable_dx (continuous_finsetSum _ fun i _ => hc i))
  intro x
  have h₀ : ∀ i, -(partialAt i (inside g n) x * F i x) =
      2 * slope g n x * (coord i x * F i x) := by
    intro i
    rw [partial_inside]
    ring
  simp only [h₀,← Finset.mul_sum,Pi.mul_apply]
  have hh := mul_le_mul_of_nonneg_left (he x) (slope_nonneg g n x)
  unfold flux at hh
  linarith only [hh]

theorem rad_sq (x : Space g) : ∑ i, coord i x * coord i x = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs,← sq]
  rfl

def grad (w : Space g → ℝ) : VField g := fun i => partialAt i w
def radial (w : Space g → ℝ) := flux (grad w)
def cross (w f : Space g → ℝ) (x : Space g) := ∑ i, partialAt i w x * partialAt i f x

theorem radial_smooth (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (radial w) :=
  ContDiff.sum (s := Finset.univ) fun i _ => (coord_smooth i).mul (smooth_partial hw i)

theorem cross_smooth (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cross w f) :=
  ContDiff.sum fun i _ => (smooth_partial hw i).mul (smooth_partial hf i)

theorem cross_nonneg (w : Space g → ℝ) (x : Space g) : 0 ≤ cross w w x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem cross_comm (w f : Space g → ℝ) : cross w f = cross f w := by
  ext x
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Carleman
end HeatSelection
