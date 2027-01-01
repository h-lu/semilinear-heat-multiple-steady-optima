module

public import HeatProof.Minors

/-!
# The ball estimate for all weak second derivatives of a smooth Dirichlet function

The dense class consists of the defining polynomial times an arbitrary
smooth function. The mixed partials are controlled one by one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ w : Space g → ℝ}

def lap (w : Space g → ℝ) : Space g → ℝ := ∑ i, partialAt i (partialAt i w)

theorem lap_smooth (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (lap w) :=
  by
    rw [show lap w = fun x => ∑ i, partialAt i (partialAt i w) x from
      funext fun x => Finset.sum_apply x _ _]
    exact ContDiff.sum fun i _ => smooth_partial (smooth_partial hw i) i

theorem continuous_sum {ι : Type} {f : ι → Space g → ℝ} (s : Finset ι)
    (hf : ∀ i, Continuous (f i)) : Continuous (∑ i ∈ s, f i) := by
  rw [show (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x from
    funext fun x => Finset.sum_apply x _ _]
  exact continuous_finsetSum s fun i _ => hf i

theorem field_sum {ι : Type} {f : ι → Space g → ℝ} {s : Finset ι}
    (hf : ∀ i, Continuous (f i)) :
    field (∑ i ∈ s, f i) (continuous_sum s hf) =
      ∑ i ∈ s, field (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact field_zero _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [field_add (hf i) (continuous_sum s hf), ih]

def hessian (hw : ContDiff ℝ ∞ w) (i j : Fin g.n) : H g :=
  field (partialAt j (partialAt i w)) (smooth_partial (smooth_partial hw i) j).continuous

theorem lap_field (hw : ContDiff ℝ ∞ w) :
    field (lap w) (lap_smooth hw).continuous = ∑ i, hessian hw i i :=
  field_sum (f := fun i => partialAt i (partialAt i w))
    (fun i => (smooth_partial (smooth_partial hw i) i).continuous)

theorem wall_dirichlet (hg : Allowed g) (h : ContDiff ℝ ∞ φ) :
    Dirichlet (field (wall g * φ) ((wall_smooth g).mul h).continuous)
      (field (lap (wall g * φ)) (lap_smooth ((wall_smooth g).mul h)).continuous) := by
  have hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
  exact ⟨_,hessian hw,wall_trace hg h,fun i j => weakD_smooth (smooth_partial hw i) j,
    lap_field hw⟩

theorem minor_bound (hg : Allowed g) (h : ContDiff ℝ ∞ φ) (i j : Fin g.n) :
    let hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
    ‖hessian hw i j‖ ^ 2 ≤ ⟪hessian hw i i,hessian hw j j⟫_ℝ := by
  intro hw
  rw [← real_inner_self_eq_norm_sq]
  by_cases he : i = j
  · subst j
    exact le_rfl
  have h1 := minor_flux_bound hg h he
  have hc (i j : Fin g.n) := (smooth_partial (minorFlux_smooth hw i j) i).continuous
  rw [← integral_add (continuous_integrable_dx (hc i j)) (continuous_integrable_dx (hc j i))]
    at h1
  have hc' (i j : Fin g.n) := (smooth_partial (smooth_partial hw i) j).continuous
  simp_rw [div_minorFlux hw] at h1
  rw [integral_const_mul,integral_sub] at h1
  swap
  · exact continuous_integrable_dx ((hc' i i).mul (hc' j j))
  swap
  · exact continuous_integrable_dx ((hc' i j).mul (hc' i j))
  simp only [hessian,field_inner_field]
  linarith only [h1]

theorem hessian_sum_bound (hg : Allowed g) (h : ContDiff ℝ ∞ φ) :
    let hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
    (∑ i, ∑ j, ‖hessian hw i j‖ ^ 2) ≤
      ‖field (lap (wall g * φ)) (lap_smooth hw).continuous‖ ^ 2 := by
  intro hw
  rw [lap_field hw,← real_inner_self_eq_norm_sq,sum_inner]
  exact Finset.sum_le_sum fun i _ => by
    rw [inner_sum]
    exact Finset.sum_le_sum fun j _ => minor_bound hg h i j

theorem hessian_bound (hg : Allowed g) (h : ContDiff ℝ ∞ φ) (i j : Fin g.n) :
    let hw : ContDiff ℝ ∞ (wall g * φ) := (wall_smooth g).mul h
    ‖hessian hw i j‖ ≤ ‖field (lap (wall g * φ)) (lap_smooth hw).continuous‖ := by
  intro hw
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply le_trans _ (hessian_sum_bound hg h)
  apply le_trans _ (Finset.single_le_sum (f := fun r => ∑ s, ‖hessian hw r s‖^2)
    (fun _ _ => Finset.sum_nonneg
    (fun _ _ => sq_nonneg _)) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun s => ‖hessian hw i s‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end HeatSelection
