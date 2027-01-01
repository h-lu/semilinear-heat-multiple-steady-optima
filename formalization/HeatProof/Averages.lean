module

public import HeatProof.Translation

/-!
# Local averages of interior tests
The state is extended by zero. Averages are left unnormalized, so no
division by a volume is needed until the radius has been chosen positive.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ : Space g → ℝ} {δ : ℝ}

def shifts (g : Geometry) (δ : ℝ) : Measure (Space g) := volume.restrict (Metric.ball 0 δ)

instance shifts_finite (g : Geometry) (δ : ℝ) : IsFiniteMeasure (shifts g δ) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem shifts_pos (g : Geometry) (h : 0 < δ) : 0 < (shifts g δ).real univ := by
  rw [Measure.real,shifts,Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ h).ne' measure_ball_lt_top.ne

def localSum (δ : ℝ) (φ : Space g → ℝ) (x : Space g) : ℝ :=
  ∫ v, φ (x+v) ∂shifts g δ

theorem Test.localSum_continuous (hφ : Test (domain g) φ) (δ : ℝ) :
    Continuous (localSum δ φ) := by
  obtain ⟨C,hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hc := hφ.1.continuous
  refine continuous_of_dominated (F := fun x v => φ (x+v))
    (fun x => Continuous.aestronglyMeasurable (by fun_prop))
    (fun x => Eventually.of_forall fun v => hC _) (integrable_const C) ?_
  exact Eventually.of_forall fun v => hc.comp (continuous_id.add continuous_const)

theorem ballWeight_mem (x : Space g) (δ : ℝ) :
    MemLp ((Metric.ball x δ).indicator fun _ => (1:ℝ)) 2 (dx g) :=
  memLp_indicator_const _ measurableSet_ball.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))

def ballWeight (x : Space g) (δ : ℝ) : H g := (ballWeight_mem x δ).toLp _

theorem ballWeight_norm (x : Space g) (δ : ℝ) :
    ‖ballWeight x δ‖ ≤ ‖field (fun _ : Space g => (1:ℝ)) continuous_const‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(ballWeight_mem x δ).coeFn_toLp,field_ae
    (hf := continuous_const (X := Space g) (y := (1:ℝ)))] with z h1 h2
  rw [ballWeight,h1,h2]
  exact norm_indicator_le_norm_self _ _

theorem Test.localSum_inner (hφ : Test (domain g) φ) (x : Space g) (δ : ℝ) :
    localSum δ φ x = ⟪field φ hφ.1.continuous, ballWeight x δ⟫_ℝ := by
  rw [field_inner]
  have he : (∫ z, φ z • (ballWeight x δ) z ∂dx g) =
      ∫ z, (Metric.ball x δ).indicator φ z ∂dx g := by
    apply integral_congr_ae
    filter_upwards [(ballWeight_mem x δ).coeFn_toLp] with z hz
    rw [ballWeight,hz]
    simp only [indicator,smul_eq_mul]
    split <;> simp
  rw [he,dx,setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    simp [indicator,hφ.vanish hz]),← integral_add_left_eq_self _ x,localSum,shifts,
    ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  simp only [indicator,Metric.mem_ball,dist_zero_right]
  rw [show dist (x+v) x = ‖v‖ by rw [add_comm,dist_add_self_left]]

theorem Test.correlation_integrable (hφ : Test (domain g) φ) (δ : ℝ) :
    Integrable (Function.uncurry fun v x => φ x * φ (x+v)) ((shifts g δ).prod (dx g)) := by
  obtain ⟨C,hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hc := hφ.1.continuous
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by
    unfold Function.uncurry; fun_prop)) (C*C) ?_
  refine Eventually.of_forall fun p => ?_
  rw [Function.uncurry_apply_pair, norm_mul]
  exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))

theorem Test.average_error (hφ : Test (domain g) φ) (hδ : 0 < δ) :
    ‖field φ hφ.1.continuous‖ ≤
      ‖field (localSum δ φ) (hφ.localSum_continuous δ)‖ / (shifts g δ).real univ +
      δ * gradSize (firstPair φ hφ.1).2 := by
  let μ := shifts g δ
  let a := field φ hφ.1.continuous
  let b := field (localSum δ φ) (hφ.localSum_continuous δ)
  let C := gradSize (firstPair φ hφ.1).2
  have hc : 0 ≤ C := gradSize_nonneg _
  have hm : 0 < μ.real univ := shifts_pos g hδ
  rcases (norm_nonneg a).eq_or_lt with h|h
  · change ‖a‖ ≤ ‖b‖ / μ.real univ + δ*C
    rw [← h]
    positivity
  have he : (∫ v, ∫ x, φ x * φ (x+v) ∂dx g ∂μ) = ⟪a,b⟫_ℝ := by
    rw [integral_integral_swap (hφ.correlation_integrable δ),field_inner_field]
    simp only [localSum,integral_const_mul]
  have hle : (∫ _ : Space g, ‖a‖^2 - δ * ‖a‖ * C ∂μ) ≤
      ∫ v, ∫ x, φ x * φ (x+v) ∂dx g ∂μ := by
    apply integral_mono_ae (integrable_const _) (hφ.correlation_integrable δ).integral_prod_left
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0:Space g))
      (ε := δ))] with v hv
    have hv' := (mem_ball_zero_iff.mp hv).le
    exact sub_le_comm.mp ((hφ.correlation_shift v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv' h.le) hc))
  rw [he,integral_const,smul_eq_mul] at hle
  have hb := hle.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  change ‖a‖ ≤ ‖b‖ / μ.real univ + δ*C
  rw [← sub_le_iff_le_add,le_div_iff₀ hm]
  apply (mul_le_mul_iff_left₀ h).mp
  linarith only [hb]

end HeatSelection
