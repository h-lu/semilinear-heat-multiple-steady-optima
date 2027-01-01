module

public import HeatProof.BallTrace

/-!
# A Gaussian times the defining function of the ball
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


open Carleman

variable {x z : Space g} {α : ℝ} {f : Space g → ℝ}

theorem partial_move (hf : ContDiff ℝ ∞ f) (i : Fin g.n) (z : Space g) :
    partialAt i (f ∘ (fun x => x-z)) = (partialAt i f) ∘ (fun x => x-z) := by
  funext x
  unfold partialAt
  rw [fderiv_comp x (hf.differentiable (by simp) (x-z))
    ((show DifferentiableAt ℝ (fun x => x) x from differentiableAt_id).sub_const z),fderiv_sub_const,fderiv_fun_id]
  rfl

theorem twice_profile (α : ℝ) (x : Space g) (i : Fin g.n) :
    partialAt i (partialAt i (profile α)) x =
      (4*α^2*(coord i x * coord i x)-2*α)*profile α x := by
  have he : partialAt i (profile α) = (-1:ℝ) • (slopeK α * coord i) := by
    ext y
    rw [partial_profile,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [he,partial_smul (φ := slopeK α * coord i)
    ((slope_smooth _ _).mul (coord_smooth i)),partial_mul (slope_smooth _ _) (coord_smooth i),
    partial_coord]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,partial_slope,↓reduceIte]
  simp only [slopeK,Pi.smul_apply,smul_eq_mul]
  ring

def gauss (α : ℝ) (z : Space g) : Space g → ℝ := profile α ∘ (fun x => x-z)

theorem gauss_smooth (α : ℝ) (z : Space g) : ContDiff ℝ ∞ (gauss α z) :=
  (profile_smooth _ _).comp (contDiff_id.sub contDiff_const)

theorem twice_wall (α : ℝ) (x z : Space g) (i : Fin g.n) :
    partialAt i (partialAt i (wall g * gauss α z)) x =
    (4*α^2*wall g x*(coord i (x-z)*coord i (x-z)) - 2*α*wall g x - 2 +
     4*α*((coord i (x-z)*coord i (x-z)) + coord i x*coord i x - coord i z*coord i z)) *
      gauss α z x := by
  rw [hess_wall_mul (gauss_smooth α z),gauss,partial_move (profile_smooth _ _),
    partial_move (smooth_partial (profile_smooth _ _) _)]
  simp only [Function.comp_apply,twice_profile,partial_profile,↓reduceIte,slopeK,Pi.smul_apply,
    smul_eq_mul]
  simp only [coord,map_sub]
  ring

theorem lap_barrier (α : ℝ) (x z : Space g) :
    lap (wall g * gauss α z) x =
      (wall g x * (4*α^2*‖x-z‖^2 - 2*α*g.n - 4*α) +
        (4*α*‖x-z‖^2 - 2*g.n) + 4*α*wall g z) * gauss α z x := by
  simp only [lap,Finset.sum_apply,twice_wall,← Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,rad_sq]
  simp only [wall]
  ring

end HeatSelection.Switch
