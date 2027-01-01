module

public import HeatProof.Flux

/-!
# Nonnegative integral of every principal Hessian minor

For a smooth function divisible by the defining polynomial the two
coordinate fluxes have nonnegative total radial component on the sphere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ : Space g → ℝ} {i j : Fin g.n}

def minorFlux (i j : Fin g.n) (w : Space g → ℝ) : Space g → ℝ :=
  partialAt i w * partialAt j (partialAt j w) -
    partialAt j w * partialAt j (partialAt i w)

theorem minorFlux_smooth (h : ContDiff ℝ ∞ φ) (i j : Fin g.n) :
    ContDiff ℝ ∞ (minorFlux i j φ) :=
  ((smooth_partial h i).mul (smooth_partial (smooth_partial h j) j)).sub
    ((smooth_partial h j).mul (smooth_partial (smooth_partial h i) j))

theorem partial_minorFlux (h : ContDiff ℝ ∞ φ) (i j : Fin g.n) (x : Space g) :
    partialAt i (minorFlux i j φ) x =
    partialAt i φ x * partialAt i (partialAt j (partialAt j φ)) x +
      partialAt j (partialAt j φ) x * partialAt i (partialAt i φ) x -
    (partialAt j φ x * partialAt i (partialAt j (partialAt i φ)) x +
      partialAt j (partialAt i φ) x * partialAt i (partialAt j φ) x) := by
  have hi := smooth_partial h i
  have hj := smooth_partial h j
  have h1 : ContDiff ℝ ∞ (partialAt i φ * partialAt j (partialAt j φ)) :=
    hi.mul (smooth_partial hj j)
  have h2 : ContDiff ℝ ∞ (partialAt j φ * partialAt j (partialAt i φ)) :=
    hj.mul (smooth_partial hi j)
  rw [minorFlux,partial_sub h1 h2,partial_mul hi (smooth_partial hj j),
    partial_mul hj (smooth_partial hi j)]
  rfl

theorem div_minorFlux (h : ContDiff ℝ ∞ φ) (i j : Fin g.n) (x : Space g) :
    partialAt i (minorFlux i j φ) x + partialAt j (minorFlux j i φ) x =
      2 * (partialAt i (partialAt i φ) x * partialAt j (partialAt j φ) x -
        partialAt j (partialAt i φ) x * partialAt j (partialAt i φ) x) := by
  rw [partial_minorFlux h,partial_minorFlux h,partial_comm (smooth_partial h j) i j,
    partial_comm (smooth_partial h i) i j,partial_comm h i j]
  ring

def fluxError (i j : Fin g.n) (φ : Space g → ℝ) : Space g → ℝ :=
  fun x =>
    partialAt i φ x * partialAt j (partialAt j (wall g * φ)) x -
    partialAt j φ x * partialAt j (partialAt i (wall g * φ)) x -
    2 * coord i x * φ x * partialAt j (partialAt j φ) x +
    2 * coord j x * φ x * partialAt j (partialAt i φ) x

theorem fluxError_continuous (h : ContDiff ℝ ∞ φ) (i j : Fin g.n) :
    Continuous (fluxError i j φ) := by
  have hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
  have hi := smooth_partial h i
  have hj := smooth_partial h j
  have h1 := (smooth_partial (smooth_partial hw j) j).continuous
  have h2 := (smooth_partial (smooth_partial hw i) j).continuous
  have h3 := (smooth_partial hj j).continuous
  have h4 := (smooth_partial hi j).continuous
  have h5 := (coord_smooth i).continuous
  have h6 := (coord_smooth j).continuous
  have h7 := hi.continuous
  have h8 := hj.continuous
  have h9 := h.continuous
  unfold fluxError
  fun_prop

theorem minorFlux_split (h : ContDiff ℝ ∞ φ) (hne : i ≠ j) (x : Space g) :
    minorFlux i j (wall g * φ) x = wall g x * fluxError i j φ x +
      4 * coord i x * (φ x)^2 +
      4 * coord j x * φ x * (coord i x * partialAt j φ x - coord j x * partialAt i φ x) := by
  simp only [minorFlux,fluxError,Pi.sub_apply,Pi.mul_apply,hess_wall_mul h,ite_eq_right hne, ↓reduceIte]
  simp only [partial_wall_mul h,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem minor_flux_bound (hg : Allowed g) (h : ContDiff ℝ ∞ φ) (hne : i ≠ j) :
    0 ≤ (∫ x, partialAt i (minorFlux i j (wall g * φ)) x ∂dx g) +
      (∫ x, partialAt j (minorFlux j i (wall g * φ)) x ∂dx g) := by
  have hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
  have hb : Continuous (fun x => coord i x * fluxError i j φ x + coord j x * fluxError j i φ x) :=
    ((coord_smooth i).continuous.mul (fluxError_continuous h i j)).add
      ((coord_smooth j).continuous.mul (fluxError_continuous h j i))
  apply pair_div_nonneg hg (minorFlux_smooth hw i j) (minorFlux_smooth hw j i) hb
  intro x
  rw [minorFlux_split h hne,minorFlux_split h hne.symm]
  linarith only [sq_nonneg (coord i x * φ x),sq_nonneg (coord j x * φ x)]

end HeatSelection
