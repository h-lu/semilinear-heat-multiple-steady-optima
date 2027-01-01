module

public import HeatProof.Definitions
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The spatial graph in §2.1

Distributional derivatives and the Laplacian are single valued on the given
quotient spaces. We work with real tests for both real and complex fields.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


theorem domain_open (g : Geometry) : IsOpen (domain g) := Metric.isOpen_ball

theorem actuator_measurable (g : Geometry) : MeasurableSet (actuator g) := measurableSet_ball

theorem exterior_measurable (g : Geometry) : MeasurableSet (exterior g) :=
  (domain_open g).measurableSet.diff (actuator_measurable g)

theorem du_le_dx (hg : Allowed g) : du g ≤ dx g :=
  Measure.restrict_mono (Metric.ball_subset_ball hg.2.2.2.le) le_rfl

theorem dz_le_dx (g : Geometry) : dz g ≤ dx g :=
  Measure.restrict_mono sdiff_subset le_rfl

instance dx_finite (g : Geometry) : IsFiniteMeasure (dx g) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

instance du_finite (g : Geometry) : IsFiniteMeasure (du g) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

instance dz_finite (g : Geometry) : IsFiniteMeasure (dz g) :=
  ⟨((dz_le_dx g) univ).trans_lt (measure_lt_top _ _)⟩

theorem dx_ae (g : Geometry) : ∀ᵐ ξ ∂dx g, ξ ∈ domain g :=
  ae_restrict_mem (domain_open g).measurableSet

theorem dx_pos (hg : Allowed g) : 0 < (dx g).real univ := by
  rw [Measure.real, dx, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (hg.2.2.1.trans hg.2.2.2)).ne'
    measure_ball_lt_top.ne

theorem continuous_mem_dx {E : Type} [NormedAddCommGroup E] {f : Space g → E}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p (dx g) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space g) g.R).exists_bound_of_continuousOn
    hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [dx_ae g] with ξ hξ
  exact hC ξ (Metric.ball_subset_closedBall hξ)

variable {𝕜 : Type} [RCLike 𝕜]

theorem smooth_partial {φ : Space g → 𝕜} (h : ContDiff ℝ ∞ φ) (i : Fin g.n) :
    ContDiff ℝ ∞ (partialAt i φ) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Evaluation of a continuous field in the spatial Hilbert space. -/
def field (f : Space g → 𝕜) (hf : Continuous f) : Lp 𝕜 2 (dx g) :=
  (continuous_mem_dx hf 2).toLp _

theorem field_ae {f : Space g → 𝕜} {hf : Continuous f} :
    ⇑(field f hf) =ᵐ[dx g] f :=
  (continuous_mem_dx hf 2).coeFn_toLp

theorem field_limit {f : ℕ → Space g → 𝕜} (hf : ∀ k, Continuous (f k))
    {u : Lp 𝕜 2 (dx g)} :
    Tendsto (fun k => field (f k) (hf k)) atTop (𝓝 u) ↔
    Tendsto (fun k => eLpNorm (fun ξ => f k ξ - u ξ) 2 (dx g)) atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  apply tendsto_congr'
  filter_upwards with k
  exact eLpNorm_congr_ae ((field_ae (hf := hf k)).sub (EventuallyEq.refl _ _))

theorem test_pairing_integrable {φ : Space g → ℝ} (hφ : Continuous φ)
    (a : Lp 𝕜 2 (dx g)) : Integrable (fun ξ => φ ξ • a ξ) (dx g) :=
  ((continuous_mem_dx hφ 2).smul (Lp.memLp a) (r := 1)).integrable le_rfl

/-- The fundamental lemma applied on Ω, with the measure of the reviewed graph. -/
theorem eq_of_test_pairings {a b : Lp 𝕜 2 (dx g)}
    (h : ∀ φ : Space g → ℝ, Test (domain g) φ →
      (∫ ξ, φ ξ • a ξ ∂dx g) = ∫ ξ, φ ξ • b ξ ∂dx g) : a = b := by
  have hi : IntegrableOn (fun ξ => a ξ - b ξ) (domain g) volume :=
    ((Lp.memLp a).sub (Lp.memLp b)).integrable (by norm_num)
  have hz := (domain_open g).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hi.locallyIntegrableOn
  apply Lp.ext
  have he : ∀ᵐ ξ ∂dx g, a ξ - b ξ = 0 := by
    apply (ae_restrict_iff' (domain_open g).measurableSet).mpr
    apply hz
    intro φ hs hc ht
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain g) (by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (ht hx')), zero_smul])]
    simp only [smul_sub]
    change (∫ x, φ x • a x - φ x • b x ∂dx g) = 0
    rw [integral_sub (test_pairing_integrable hs.continuous a)
      (test_pairing_integrable hs.continuous b), h φ ⟨hs,hc,ht⟩, sub_self]
  exact he.mono fun _ e => sub_eq_zero.mp e

theorem WeakD.unique {i : Fin g.n} {v a b : Lp 𝕜 2 (dx g)}
    (ha : WeakD i v a) (hb : WeakD i v b) : a = b :=
  eq_of_test_pairings fun φ hφ => (ha φ hφ).trans (hb φ hφ).symm

theorem Dirichlet.unique {v a b : Lp 𝕜 2 (dx g)} (ha : Dirichlet v a)
    (hb : Dirichlet v b) : a = b := by
  obtain ⟨G,D,hG,hD,rfl⟩ := ha
  obtain ⟨G',D',hG',hD',rfl⟩ := hb
  have h : G = G' := funext fun i => (hG.1 i).unique (hG'.1 i)
  subst G'
  exact Finset.sum_congr rfl fun i _ => (hD i i).unique (hD' i i)

end HeatSelection
