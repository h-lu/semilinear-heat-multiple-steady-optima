module

public import HeatProof.IntervalODE

/-!
# Identification with the exact Dirichlet graph by Green's identity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {X Y Z F G : H (segment r R)} {φ : Point → ℝ}

theorem read_partial (r R : ℝ) (h : ContDiff ℝ ∞ φ) (x : ℝ) :
    HasDerivAt (read φ) (read (partialAt (g := segment r R) 0 φ) x) x := by
  have ha : HasDerivAt axis (axis 1) x := axis.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt
  rw [axis_one] at ha
  exact ((h.differentiable (by simp) (axis x)).hasFDerivAt).comp_hasDerivAt x ha

theorem read_wall (r : ℝ) (hR : 0 ≤ R) (h : ContDiff ℝ ∞ φ) :
    Ends R (read (wall (segment r R)*φ))
      (read (partialAt (g := segment r R) 0 (wall (segment r R)*φ)))
      (read (lap (wall (segment r R)*φ))) := by
  have hw : ContDiff ℝ ∞ (wall (segment r R)*φ) :=
    (wall_smooth (segment r R)).mul h
  have h₁ := smooth_partial hw 0
  have h₂ := smooth_partial h₁ 0
  have he : lap (wall (segment r R)*φ) =
      partialAt (g := segment r R) 0 (partialAt (g := segment r R) 0 (wall (segment r R)*φ)) := by
    simp [lap,segment]
  rw [he]
  refine ⟨⟨Primitive.of_deriv_all (h₁.continuous.comp axis.continuous)
    (read_partial r R hw) (neg_le_self hR), Primitive.of_deriv_all
      (h₂.continuous.comp axis.continuous) (read_partial r R h₁) (neg_le_self hR)⟩,?_,?_⟩ <;>
    simp [read,wall,segment]

theorem read_field {h : Continuous φ} (r R : ℝ) :
    read (field (g := segment r R) φ h) =ᵐ[dt (-R) R] read φ :=
  (axis_domain_map r R).quasiMeasurePreserving.ae field_ae

theorem Ends.dirichlet (he : Ends R u v f) (hg : Allowed (segment r R))
    (hu : read X =ᵐ[dt (-R) R] u) (hf : read F =ᵐ[dt (-R) R] f) : Dirichlet X F := by
  have htest {A B : H (segment r R)} (hd : Dirichlet A B) : ⟪X,B⟫_ℝ = ⟪F,A⟫_ℝ := by
    apply Carleman.dirichlet_induction hg (Q := fun A B => ⟪X,B⟫_ℝ = ⟪F,A⟫_ℝ) _ _ hd
    · intro φ h
      have hw := read_wall r hg.outer_pos.le h
      rw [read_inner,read_inner]
      exact (integral_congr_ae (hu.mul (read_field r R))).trans
        ((he.symm hw hg.outer_pos.le).trans (integral_congr_ae (hf.mul (read_field r R))).symm)
    intro A B a b he' ha hb
    exact tendsto_nhds_unique ((tendsto_const_nhds (x := X)).inner hb)
      (((tendsto_const_nhds (x := F)).inner ha).congr fun n => (he' n).symm)
  obtain ⟨Z,hz,_⟩ := poisson_exists hg F
  obtain ⟨A,hA,_⟩ := poisson_exists hg (X-Z)
  have h₀ : ⟪X-Z,X-Z⟫_ℝ = 0 := by
    rw [inner_sub_left,htest hA,hz.symm_inner hA,sub_self]
  rwa [show X = Z from sub_eq_zero.mp (inner_self_eq_zero.mp h₀)]

theorem read_exists (r : ℝ) (hu : MemLp u 2 (dt (-R) R)) :
    ∃ X : H (segment r R), read X =ᵐ[dt (-R) R] u := by
  have hm := MeasurePreserving.symm axis.toMeasurableEquiv (axis_domain_map r R)
  have hv := hu.comp_measurePreserving hm
  refine ⟨hv.toLp _,?_⟩
  filter_upwards [(axis_domain_map r R).quasiMeasurePreserving.ae hv.coeFn_toLp] with x hx
  exact hx.trans (congrArg u (axis.symm_apply_apply x))

theorem read_dirichlet (hg : Allowed (segment r R)) (hd : Dirichlet X F) :
    ∃ u v, Ends R u v (read F) ∧ read X =ᵐ[dt (-R) R] u := by
  have hR : 0 < R := hg.outer_pos
  obtain ⟨u,v,he⟩ := Ends.solve ((read_mem F).integrable (by norm_num)) hR
  obtain ⟨Z,hZ⟩ := read_exists r (dt_memLp (he.cont (neg_le_self hR.le)) 2)
  have h := he.dirichlet hg hZ (EventuallyEq.refl _ _)
  exact ⟨u,v,he,(hd.injective h hg).symm ▸ hZ⟩

end HeatSelection.Cubic
