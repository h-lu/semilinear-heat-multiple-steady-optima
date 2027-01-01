module

public import HeatProof.Weak
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Translation of a compactly supported function

The correlation inequality uses real translations in the ambient Euclidean
space and the actual weak-gradient norm on the state ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ ψ : Space g → ℝ}

/-- Derivative along an arbitrary displacement. -/
theorem derivative_coord (φ : Space g → ℝ) (x v : Space g) :
    fderiv ℝ φ x v = ∑ i, v i * partialAt i φ x := by
  have h := (EuclideanSpace.basisFun (Fin g.n) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] at h
  exact (congrArg (fderiv ℝ φ x) h.symm).trans (by simp [map_sum,partialAt])

theorem Test.translate_norm (hφ : Test (domain g) φ) (v : Space g) :
    ‖field (fun x => φ (x+v)) (hφ.1.continuous.comp (continuous_id.add continuous_const))‖ ≤
    ‖field φ hφ.1.continuous‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,field_inner_field,
    field_inner_field,hφ.integral_mul,← integral_add_right_eq_self (μ := volume) (fun x => φ x * φ x) v]
  refine integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => mul_self_nonneg _) ?_
  exact (measurePreserving_add_right _ v).integrable_comp_of_integrable
    (hφ.integrable_mul hφ.1.continuous)

theorem Test.translate_pairing (hφ : Test (domain g) φ) (hψ : Test (domain g) ψ)
    (v : Space g) :
    |∫ x, φ x * ψ (x+v) ∂dx g| ≤ ‖field φ hφ.1.continuous‖ * ‖field ψ hψ.1.continuous‖ := by
  have hc : Continuous (fun x => ψ (x+v)) := hψ.1.continuous.comp (continuous_id.add continuous_const)
  rw [← field_inner_field hφ.1.continuous hc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hψ.translate_norm v) (norm_nonneg _))

def correlation (φ : Space g → ℝ) (v : Space g) (t : ℝ) : ℝ :=
  ∫ x, φ x * φ (x+t • v) ∂dx g

theorem Test.correlation_deriv (hφ : Test (domain g) φ) (v : Space g) (t : ℝ) :
    HasDerivAt (correlation φ v) (∫ x, φ x * fderiv ℝ φ (x+t • v) v ∂dx g) t := by
  have hdf := (hφ.1.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨C,hC⟩ := (hφ.2.1.fderiv ℝ).exists_bound_of_continuous hdf
  let F := fun t : ℝ => fun x => φ x * φ (x+t • v)
  let D := fun t : ℝ => fun x => φ x * fderiv ℝ φ (x+t • v) v
  have hc := hφ.1.continuous
  have hF (t : ℝ) : Continuous (F t) := by unfold F; fun_prop
  have hD (t : ℝ) : Continuous (D t) := by unfold D; fun_prop
  have hb : Continuous (fun x => ‖φ x‖ * (C * ‖v‖)) := hc.norm.mul continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (μ := dx g) (univ_mem (f := 𝓝 t)) (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    (continuous_integrable_dx (hF t)) (hD t).aestronglyMeasurable ?_
    (continuous_integrable_dx hb) ?_).2
  · refine Eventually.of_forall fun x r _ => ?_
    unfold D
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ φ _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v))) (norm_nonneg _)
  · refine Eventually.of_forall fun x r _ => ?_
    have hl : HasDerivAt (fun r : ℝ => x+r • v) v r := by
      simpa using ((hasDerivAt_id' r).smul_const v).const_add x
    exact (((hφ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hl).const_mul (φ x))


def gradSize (G : Gradient g) : ℝ := ∑ i, ‖G i‖

theorem gradSize_nonneg (G : Gradient g) : 0 ≤ gradSize G :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem gradSize_sub (G A : Gradient g) : gradSize (G-A) ≤ gradSize G + gradSize A := by
  unfold gradSize
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_sub_le _ _

theorem Test.correlation_le (hφ : Test (domain g) φ) (v : Space g) (t : ℝ) :
    ‖deriv (correlation φ v) t‖ ≤
      ‖v‖ * ‖field φ hφ.1.continuous‖ * gradSize (firstPair φ hφ.1).2 := by
  have hi (i : Fin g.n) : Integrable (fun x =>
      φ x * (v i * partialAt i φ (x + t • v))) (dx g) := by
    apply continuous_integrable_dx
    have h1 := hφ.1.continuous
    have h2 := (smooth_partial hφ.1 i).continuous
    fun_prop
  rw [(hφ.correlation_deriv v t).deriv]
  simp_rw [derivative_coord,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),gradSize,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp_rw [mul_left_comm (φ _) (v i)]
  rw [integral_const_mul,norm_mul,Real.norm_eq_abs (∫ x, _ ∂dx g),mul_assoc]
  exact mul_le_mul (PiLp.norm_apply_le v i) (hφ.translate_pairing
    (hφ.partial_isTest i) (t • v)) (abs_nonneg _) (norm_nonneg _)

theorem Test.correlation_shift (hφ : Test (domain g) φ) (v : Space g) :
    ‖field φ hφ.1.continuous‖^2 - (∫ x, φ x * φ (x+v) ∂dx g) ≤
      ‖v‖ * ‖field φ hφ.1.continuous‖ * gradSize (firstPair φ hφ.1).2 := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := correlation φ v)
    (fun t _ => (hφ.correlation_deriv v t).differentiableAt)
    (fun t _ => hφ.correlation_le v t) convex_univ (mem_univ (1:ℝ)) (mem_univ (0:ℝ))
  simp only [correlation,zero_smul,add_zero,one_smul,zero_sub,norm_neg,norm_one,
    mul_one,Real.norm_eq_abs] at h
  rw [← real_inner_self_eq_norm_sq,field_inner_field]
  exact (le_abs_self _).trans h

end HeatSelection
