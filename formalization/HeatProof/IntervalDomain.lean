module

public import HeatProof.FrequencyTheorem

/-!
# Real coordinates and Lebesgue measures for the interval case
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

abbrev segment (r R : ℝ) : Geometry := ⟨1,r,R⟩

abbrev Point := EuclideanSpace ℝ (Fin 1)

def axis : ℝ ≃ₗᵢ[ℝ] Point := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem allowed (hr : 0 < r) (hr' : r < R) : Allowed (segment r R) :=
  ⟨le_rfl,by change 1 ≤ (3:ℕ); decide,hr,hr'⟩

theorem axis_one : axis 1 = EuclideanSpace.single 0 1 := by
  have h := (OrthonormalBasis.singleton (Fin 1) ℝ).repr_self 0
  rw [OrthonormalBasis.singleton_apply] at h
  exact h

theorem axis_embedding : MeasurableEmbedding axis := axis.toMeasurableEquiv.measurableEmbedding

@[simp] theorem norm_axis (x : ℝ) : ‖axis x‖ = |x| := by rw [axis.norm_map,Real.norm_eq_abs]

@[simp] theorem axis_domain (x : ℝ) :
    axis x ∈ domain (segment r R) ↔ |x| < R := by
  simp [domain,Metric.mem_ball,segment]

@[simp] theorem axis_actuator (x : ℝ) :
    axis x ∈ actuator (segment r R) ↔ |x| < r := by
  simp [actuator,Metric.mem_ball,segment]

@[simp] theorem axis_annulus (x : ℝ) :
    axis x ∈ annulus (segment r R) ↔ |x| < R ∧ r < |x| := by
  simp [annulus,domain,Metric.mem_ball,Metric.mem_closedBall,segment]

theorem axis_ball (R : ℝ) :
    MeasurePreserving axis (dt (-R) R) (volume.restrict (Metric.ball 0 R)) := by
  have he : axis ⁻¹' Metric.ball 0 R = Ioo (-R) R := by
    ext x
    simp only [mem_preimage,Metric.mem_ball,dist_zero_right,norm_axis,abs_lt,mem_Ioo]
  have h := axis.measurePreserving.restrict_preimage
    (Metric.isOpen_ball (x := (0:Point)) (ε := R)).measurableSet
  rw [he,Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  exact h

theorem axis_domain_map (r R : ℝ) :
    MeasurePreserving axis (dt (-R) R) (dx (segment r R)) := axis_ball R

theorem axis_input_map (r R : ℝ) :
    MeasurePreserving axis (dt (-r) r) (du (segment r R)) := axis_ball r

theorem axis_ae {P : Point → Prop} :
    (∀ᵐ x ∂dx (segment r R), P x) ↔ ∀ᵐ x ∂dt (-R) R, P (axis x) := by
  rw [← (axis_domain_map r R).map_eq,axis_embedding.ae_map_iff]

theorem axis_ae_input {P : Point → Prop} :
    (∀ᵐ x ∂du (segment r R), P x) ↔ ∀ᵐ x ∂dt (-r) r, P (axis x) := by
  rw [← (axis_input_map r R).map_eq,axis_embedding.ae_map_iff]

abbrev read (a : Point → ℝ) (x : ℝ) := a (axis x)

theorem read_mem (X : H (segment r R)) : MemLp (read X) 2 (dt (-R) R) :=
  (Lp.memLp X).comp_measurePreserving (axis_domain_map r R)

theorem read_inner (X Y : H (segment r R)) :
    ⟪X,Y⟫_ℝ = ∫ t, read X t * read Y t ∂dt (-R) R := by
  rw [L2.inner_def,← (axis_domain_map r R).integral_comp axis_embedding]
  simp only [Real.inner_apply,read]

theorem input_sq (X : U (segment r R)) :
    ‖X‖^2 = ∫ t, read X t ^ 2 ∂dt (-r) r := by
  rw [norm_sq_L2,← (axis_input_map r R).integral_comp axis_embedding]
  simp only [Real.norm_eq_abs,sq_abs,read]

end HeatSelection.Cubic
