module

public import HeatProof.WallTrace

/-!
# Integration of two coordinate divergences on the open ball

A radial flux bounded below by a multiple of the defining function has
nonnegative integrated divergence. This is proved using the cutoff limits.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {F G B : Space g → ℝ} {i j : Fin g.n}

theorem continuous_integrable_dx (hF : Continuous F) : Integrable F (dx g) :=
  (continuous_mem_dx hF 1).integrable (by norm_num)

theorem inside_integral_limit (hg : Allowed g) (hF : Continuous F) :
    Tendsto (fun k => ∫ x, inside g k x * F x ∂dx g) atTop (𝓝 (∫ x, F x ∂dx g)) := by
  have h := (inside_limit hg hF).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := field (fun _ : Space g => (1:ℝ)) continuous_const))
  simpa only [field_inner_field, Pi.mul_apply,mul_one] using h

theorem slope_integral_limit (hg : Allowed g) (hF : Continuous F) :
    Tendsto (fun k => ∫ x, slope g k x * wall g x * F x ∂dx g) atTop (𝓝 0) := by
  have h := (slope_limit hg hF).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := field (fun _ : Space g => (1:ℝ)) continuous_const))
  simpa only [field_inner_field,Pi.mul_apply,mul_one,inner_zero_left] using h

theorem pair_div_nonneg (hg : Allowed g) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hB : Continuous B)
    (h : ∀ x, wall g x * B x ≤ coord i x * F x + coord j x * G x) :
    0 ≤ (∫ x, partialAt i F x ∂dx g) + (∫ x, partialAt j G x ∂dx g) := by
  have hl := (inside_integral_limit hg (smooth_partial hF i).continuous).add
    (inside_integral_limit hg (smooth_partial hG j).continuous)
  apply le_of_tendsto_of_tendsto' (slope_integral_limit hg
    (show Continuous (fun x => 2 * B x) from continuous_const.mul hB)) hl
  intro k
  rw [(inside_test hg k).integrationByParts hF i,(inside_test hg k).integrationByParts hG j,
    ← integral_neg, ← integral_neg]
  have h1 : Continuous (fun x => -(partialAt i (inside g k) x * F x)) :=
    ((smooth_partial (inside_test hg k).1 i).continuous.mul hF.continuous).neg
  have h2 : Continuous (fun x => -(partialAt j (inside g k) x * G x)) :=
    ((smooth_partial (inside_test hg k).1 j).continuous.mul hG.continuous).neg
  rw [← integral_add (continuous_integrable_dx h1) (continuous_integrable_dx h2)]
  apply integral_mono (continuous_integrable_dx
    (((slope_continuous g k).mul (wall_smooth g).continuous).mul (continuous_const.mul hB)))
    (continuous_integrable_dx (h1.add h2))
  intro x
  simp only [partial_inside,Pi.mul_apply,Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left (h x) (slope_nonneg g k x)]

end HeatSelection
