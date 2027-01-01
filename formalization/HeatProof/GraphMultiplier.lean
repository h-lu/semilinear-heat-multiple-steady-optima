module

public import HeatProof.Conjugate

/-!
# Smooth multipliers in the graph norm of the Dirichlet Laplacian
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

theorem cont_mult (hf : Continuous f) : ∃ L : H g →L[ℝ] H g, ActsAs L f := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space g) g.R).exists_bound_of_continuousOn
    hf.continuousOn
  apply multiply_exists (K := C) hf.aestronglyMeasurable
  filter_upwards [dx_ae g] with ξ hξ
  exact hC ξ (Metric.ball_subset_closedBall hξ)

def times (hf : Continuous f) := (cont_mult hf).choose

theorem times_ae (hf : Continuous f) : ActsAs (times hf) f := (cont_mult hf).choose_spec

theorem times_field (hf : Continuous f) (hw : Continuous w) :
    times hf (field w hw) = field (f*w) (hf.mul hw) := by
  apply Lp.ext
  filter_upwards [times_ae hf (field w hw),field_ae (hf := hw),
    field_ae (hf := hf.mul hw)] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃];rfl

theorem grad_solve (hg : Allowed g) (i : Fin g.n) :
    ∃ L : H g →L[ℝ] H g, ∀ z, WeakD i ((-poisson hg) z) (L z) := by
  have hs (z : H g) : ∃ y, WeakD i ((-poisson hg) z) y ∧ ‖y‖ ≤ (2*g.R)*‖z‖ := by
    have hh : Dirichlet ((-poisson hg) z) z := by
      rw [neg_apply,← map_neg]
      simpa using poisson_spec hg (-z)
    obtain ⟨G,D,hj⟩ := hh
    exact ⟨_,hj.1.1 i,Jet.gradient_bound hj hg i⟩
  choose Z hZ using hs
  let L : H g →ₗ[ℝ] H g :=
    { toFun := Z
      map_add' := by
        intro z w
        refine (hZ _).1.unique ?_
        rw [map_add]
        exact (hZ z).1.add (hZ w).1
      map_smul' := by
        intro c z
        refine (hZ _).1.unique ?_
        rw [map_smul]
        exact (hZ z).1.smul c }
  exact ⟨L.mkContinuous (2*g.R) (fun z => (hZ z).2),fun z => (hZ z).1⟩

def gradOp (hg : Allowed g) (i : Fin g.n) := (grad_solve hg i).choose

theorem gradOp_apply (hg : Allowed g) {y z : H g} (hy : Dirichlet y z)
    {d : H g} (hd : WeakD i y d) : gradOp hg i z = d := by
  refine ((grad_solve hg i).choose_spec z).unique ?_
  rw [neg_apply,← map_neg,hy.inverse hg]
  exact hd

/-- The Laplacian of the product as a function of the original Laplacian. -/
def lapOp (hg : Allowed g) (hf : ContDiff ℝ ∞ f) : H g →L[ℝ] H g :=
  times hf.continuous + (times (lap_smooth hf).continuous).comp (-poisson hg) +
    (2:ℝ) • ∑ i, (times (smooth_partial hf i).continuous).comp (gradOp hg i)

theorem cross_field (hg : Allowed g) (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    (hd : Dirichlet (field w hw.continuous) (field (lap w) (lap_smooth hw).continuous)) :
    (∑ i, (times (smooth_partial hf i).continuous).comp (gradOp hg i))
        (field (lap w) (lap_smooth hw).continuous) =
      field (cross f w) (cross_smooth hf hw).continuous := by
  let F := fun i => partialAt i f * partialAt i w
  have hF i : Continuous (F i) := (smooth_partial hf i).continuous.mul
    (smooth_partial hw i).continuous
  have he : cross f w = ∑ i, F i := funext fun x => (Finset.sum_apply x Finset.univ F).symm
  rw [sum_apply]
  trans field (∑ i, F i) (continuous_sum _ hF)
  swap
  · congr 1
    exact he.symm
  rw [field_sum hF]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.comp_apply,gradOp_apply hg hd (weakD_smooth hw i),times_field]

end Carleman
end HeatSelection
