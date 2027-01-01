module

public import HeatProof.Poisson
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The inverse of the positive Dirichlet Laplacian
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {a b f h : H g}

def poissonLinear (hg : Allowed g) : H g →ₗ[ℝ] H g where
  toFun f := (poisson_exists hg (-f)).exists.choose
  map_add' := by
    intro f h
    refine (poisson_exists hg (-(f+h))).exists.choose_spec.injective ?_ hg
    rw [neg_add]
    exact (poisson_exists hg (-f)).exists.choose_spec.add (poisson_exists hg (-h)).exists.choose_spec
  map_smul' := by
    intro c f
    refine (poisson_exists hg (-(c • f))).exists.choose_spec.injective ?_ hg
    rw [← smul_neg]
    exact (poisson_exists hg (-f)).exists.choose_spec.smul c

theorem poissonLinear_bound (hg : Allowed g) (f : H g) :
    ‖poissonLinear hg f‖ ≤ (gap g)⁻¹ * ‖f‖ := by
  have he := (poisson_exists hg (-f)).exists.choose_spec.gap_norm hg
  rw [norm_neg] at he
  exact (le_inv_mul_iff₀ (gap_pos hg)).mpr he

def poisson (hg : Allowed g) : H g →L[ℝ] H g :=
  (poissonLinear hg).mkContinuous _ (poissonLinear_bound hg)

theorem poisson_norm (hg : Allowed g) : ‖poisson hg‖ ≤ (gap g)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_pos.mpr (gap_pos hg)).le _

theorem poisson_spec (hg : Allowed g) (f : H g) : Dirichlet (poisson hg f) (-f) :=
  (poisson_exists hg (-f)).exists.choose_spec

theorem poisson_iff (hg : Allowed g) : poisson hg f = a ↔ Dirichlet a (-f) :=
  ⟨fun he => he ▸ poisson_spec hg f,fun ha => (poisson_spec hg f).injective ha hg⟩

theorem Dirichlet.inverse (ha : Dirichlet a h) (hg : Allowed g) : poisson hg (-h) = a :=
  (poisson_iff hg).mpr (by rw [neg_neg]; exact ha)

theorem poisson_injective (hg : Allowed g) : Function.Injective (poisson hg) := by
  intro f h he
  exact neg_injective ((poisson_spec hg f).unique ((poisson_iff hg).mp he.symm))

theorem poisson_symm (hg : Allowed g) (a b : H g) :
    ⟪poisson hg a,b⟫_ℝ = ⟪a,poisson hg b⟫_ℝ := by
  have h := (poisson_spec hg a).symm_inner (poisson_spec hg b)
  simpa only [inner_neg_left,inner_neg_right,neg_inj] using h

theorem poisson_nonneg (hg : Allowed g) (a : H g) : 0 ≤ ⟪poisson hg a,a⟫_ℝ := by
  have h := (poisson_spec hg a).energy hg
  rw [inner_neg_right,neg_neg] at h
  exact (mul_nonneg (gap_pos hg).le (sq_nonneg _)).trans h

theorem poisson_positive (hg : Allowed g) : (poisson hg).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  exact ⟨poisson_symm hg,poisson_nonneg hg⟩

theorem poisson_selfAdjoint (hg : Allowed g) : IsSelfAdjoint (poisson hg) :=
  (poisson_positive hg).isSelfAdjoint

theorem poisson_dense (hg : Allowed g) : DenseRange (poisson hg) := by
  have h : (poisson hg).range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    apply eq_bot_iff.mpr
    intro f hf
    have he : ⟪poisson hg (poisson hg f),f⟫_ℝ = 0 := hf _ ⟨_,rfl⟩
    rw [poisson_symm,inner_self_eq_zero] at he
    exact (poisson_injective hg) (he.trans (map_zero _).symm)
  intro x
  change x ∈ (poisson hg).range.topologicalClosure
  rw [h]
  trivial

theorem Dirichlet.limit (hg : Allowed g) {u F : ℕ → H g} (hd : ∀ k, Dirichlet (u k) (F k))
    (hu : Tendsto u atTop (𝓝 a)) (hF : Tendsto F atTop (𝓝 f)) : Dirichlet a f := by
  have he : poisson hg (-f) = a := by
    refine tendsto_nhds_unique ((poisson hg).continuous.continuousAt.tendsto.comp hF.neg) ?_
    exact hu.congr fun k => ((hd k).inverse hg).symm
  simpa only [neg_neg] using (poisson_iff hg).mp he

end HeatSelection
