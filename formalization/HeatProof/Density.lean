module

public import HeatProof.PolynomialSolve
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Density of the smooth Dirichlet Laplacians in the state space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


namespace polys

def algebra (g : Geometry) : Subalgebra ℝ C(Space g,ℝ) where
  carrier := {f | ∃ d, (⇑f : Space g → ℝ) ∈ polys g d}
  mul_mem' := by
    rintro f p ⟨d,h⟩ ⟨e,k⟩
    exact ⟨_,mul_mem h k⟩
  add_mem' := by
    rintro f p ⟨d,h⟩ ⟨e,k⟩
    exact ⟨max d e,Submodule.add_mem _ (mono g (le_max_left d e) h) (mono g (le_max_right d e) k)⟩
  algebraMap_mem' c := ⟨0,const_mem g c _⟩

theorem separates (g : Geometry) : (algebra g).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (PiLp.ext h)
  let f : C(Space g,ℝ) := ⟨coord i,(coord_smooth i).continuous⟩
  refine ⟨coord i,⟨f,?_,rfl⟩,hi⟩
  refine ⟨1,?_⟩
  have he : coord i * (fun _ => (1:ℝ)) = coord i := mul_one _
  change coord i ∈ polys g 1
  exact he ▸ coord_mul (const_mem g 1 0) i

theorem approximate (f : C(Space g,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : C(Space g,ℝ), p ∈ algebra g ∧
      dist (field f f.continuous) (field p p.continuous) < ε := by
  let a : H g := field (fun _ => (1:ℝ)) continuous_const
  let δ := ε / (‖a‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp,h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (separates g) f (isCompact_closedBall (0:Space g) g.R) hδ
  refine ⟨p,hp,?_⟩
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt (b := δ * ‖a‖)
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (field p p.continuous) (field f f.continuous),
      field_ae (hf := p.continuous),field_ae (hf := f.continuous),dx_ae g,
      show ⇑a =ᵐ[dx g] fun _ => 1 from field_ae] with x h1 h2 h3 hx h4
    rw [h1,Pi.sub_apply,h2,h3,h4,norm_one,mul_one]
    exact (h x (Metric.ball_subset_closedBall hx)).le
  · have he : δ * (‖a‖+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]

theorem dense (g : Geometry) :
    Dense {u : H g | ∃ φ d, ∃ h : φ ∈ polys g d, field φ (smooth h).continuous = u} := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ (dx g) ℝ (p := 2) (by norm_num)
  obtain ⟨f,hf⟩ := hd.exists_dist_lt u (half_pos hε)
  have he : BoundedContinuousFunction.toLp 2 (dx g) ℝ f = field f f.continuous :=
    Lp.ext ((f.coeFn_toLp _ _ _).trans field_ae.symm)
  rw [he] at hf
  obtain ⟨p,⟨d,hp⟩,ha⟩ := approximate f.toContinuousMap (half_pos hε)
  exact ⟨field p p.continuous,⟨p,d,hp,rfl⟩,
    lt_of_le_of_lt (dist_triangle _ (field f f.continuous) _)
      ((add_lt_add hf ha).trans_eq (add_halves _))⟩

end polys

/-- Exact L² density for the image, not just for the trial functions. -/
theorem lap_dense (hg : Allowed g) :
    Dense {u : H g | ∃ p, ∃ hp : ContDiff ℝ ∞ p,
      field (lap (wall g * p)) (lap_smooth ((wall_smooth g).mul hp)).continuous = u} := by
  apply (polys.dense g).mono
  rintro _ ⟨p,d,hp,rfl⟩
  exact polys.solve hg hp

end HeatSelection
