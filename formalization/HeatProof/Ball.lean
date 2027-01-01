module

public import HeatProof.Energy
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smooth functions vanishing on the sphere

Spatial calculus for the defining polynomial of the ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ ψ : Space g → ℝ} {x : Space g} {i j : Fin g.n}

theorem partial_const (i : Fin g.n) (c : ℝ) :
    partialAt i (fun _ : Space g => c) = 0 := by
  ext x
  simp [partialAt]

theorem partial_sub (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    partialAt i (φ-ψ) = partialAt i φ - partialAt i ψ := by
  funext x
  simp only [partialAt, fderiv_sub (hφ.differentiable (by simp) x)
    (hψ.differentiable (by simp) x), sub_apply, Pi.sub_apply]

theorem partial_chain (hφ : ContDiff ℝ ∞ φ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    partialAt i (f ∘ φ) x = deriv f (φ x) * partialAt i φ x := by
  unfold partialAt
  rw [((hf (φ x)).hasDerivAt.comp_hasFDerivAt x
    (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem partial_partial (hφ : ContDiff ℝ ∞ φ) (i j : Fin g.n) :
    partialAt i (partialAt j φ) x = fderiv ℝ (fderiv ℝ φ) x
      (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j (1:ℝ)) := by
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold partialAt
  rw [fderiv_clm_apply hd (differentiableAt_const (EuclideanSpace.single j (1:ℝ)))]
  simp

theorem partial_comm (hφ : ContDiff ℝ ∞ φ) (i j : Fin g.n) :
    partialAt i (partialAt j φ) = partialAt j (partialAt i φ) := by
  funext x
  rw [partial_partial hφ,partial_partial hφ]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- A smooth defining function, positive in the state domain. -/
def wall (g : Geometry) : Space g → ℝ := fun x => g.R ^ 2 - ‖x‖ ^ 2

theorem wall_pos (hg : Allowed g) : 0 < wall g x ↔ x ∈ domain g := by
  rw [wall, sub_pos, domain, mem_ball_zero_iff, sq_lt_sq₀ (norm_nonneg _) hg.outer_pos.le]

theorem wall_smooth (g : Geometry) : ContDiff ℝ ∞ (wall g) :=
  contDiff_const.sub (contDiff_id.norm_sq ℝ)

theorem partial_wall (i : Fin g.n) :
    partialAt i (wall g) = (-2:ℝ) • coord i := by
  rw [show wall g = (fun _ : Space g => g.R^2) - (fun x => ‖x‖^2) from rfl,
    partial_sub (ψ := fun x : Space g => ‖x‖^2) contDiff_const (contDiff_id.norm_sq ℝ),partial_const]
  funext x
  simp [partialAt,fderiv_norm_sq_apply,innerSL_apply_apply,EuclideanSpace.inner_single_right,
    coord,two_smul,two_mul]

theorem partial_wall_mul (hφ : ContDiff ℝ ∞ φ) :
    partialAt i (wall g * φ) = wall g * partialAt i φ + φ * ((-2:ℝ) • coord i) := by
  rw [partial_mul (wall_smooth g) hφ,partial_wall]

theorem hess_wall_mul (hφ : ContDiff ℝ ∞ φ) :
    partialAt i (partialAt j (wall g * φ)) x =
      wall g x * partialAt i (partialAt j φ) x -
      2 * (coord i x * partialAt j φ x + coord j x * partialAt i φ x +
        (if j = i then 1 else 0) * φ x) := by
  rw [partial_wall_mul hφ,
    partial_add (φ := wall g * partialAt j φ) (ψ := φ * ((-2:ℝ) • coord j))
      ((wall_smooth g).mul (smooth_partial hφ j))
      (hφ.mul (contDiff_const.smul (coord_smooth j))),
    partial_wall_mul (smooth_partial hφ j),
    partial_mul (ψ := (-2:ℝ) • coord j) hφ (contDiff_const.smul (coord_smooth j)),
    partial_smul (coord_smooth j), partial_coord]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

end HeatSelection
