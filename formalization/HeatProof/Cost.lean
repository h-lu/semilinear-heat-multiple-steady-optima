module

public import HeatProof.Control
public import HeatProof.Energy

/-!
# Well-defined costs and order properties for all feasible inputs

These results use the feasibility relation alone. They also justify the
meaning of the periodic infimum before any compactness argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


instance dt_finite (s T : ℝ) : IsFiniteMeasure (dt s T) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem dt_univ {s t : ℝ} (hst : s ≤ t) : (dt s t).real univ = t - s := by
  rw [Measure.real, dt, Measure.restrict_apply_univ]
  exact Real.volume_real_Icc_of_le hst

theorem dt_same (s : ℝ) : dt s s = 0 := by simp [dt]

theorem dt_mono {a b s t : ℝ} (ha : a ≤ s) (hb : t ≤ b) : dt s t ≤ dt a b :=
  Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl

theorem norm_sq_integrable {α E : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (h : MemLp f 2 μ) :
    Integrable (fun z => ‖f z‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem norm_sq_L2 {α E : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Lp E 2 μ) :
    ‖v‖ ^ 2 = ∫ ξ, ‖v ξ‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

variable {P : Problem g} {T : ℝ} {x a : H g} {b : U g} {u : Input g} {y : Path g}

theorem Model.geometry (h : Model P) : Allowed g := h.1
theorem Model.beta_pos (h : Model P) : 0 < P.β := h.2.1
theorem Model.smooth (h : Model P) : ContDiff ℝ 3 P.f := h.2.2.1
theorem Model.mono (h : Model P) : Monotone P.f := h.2.2.2.1
theorem Model.f_zero (h : Model P) : P.f 0 = 0 := h.2.2.2.2.1
theorem Model.bounded (h : Model P) : MemLp P.z ∞ (dz g) := h.2.2.2.2.2
theorem Model.z_mem (h : Model P) : MemLp P.z 2 (dz g) := h.bounded.mono_exponent le_top

/-- Target as a class on D. -/
def target (h : Model P) : Z g := h.z_mem.toLp _

theorem target_ae (h : Model P) : ⇑(target h) =ᵐ[dz g] P.z := h.z_mem.coeFn_toLp

theorem res_ae (h : Model P) (a : H g) :
    ⇑(observe g a - target h) =ᵐ[dz g] HeatSelection.residual P a :=
  (Lp.coeFn_sub _ _).trans ((observe_ae a).sub (target_ae h))

theorem Model.res_mem (h : Model P) (a : H g) :
    MemLp (HeatSelection.residual P a) 2 (dz g) :=
  (Lp.memLp _).ae_eq (res_ae h a)

theorem Model.res_integrable (h : Model P) (a : H g) :
    Integrable (fun ξ => (HeatSelection.residual P a ξ) ^ 2) (dz g) :=
  (h.res_mem a).integrable_sq

theorem Model.running_eq (h : Model P) (a : H g) (v : U g) :
    running P a v = ‖v‖ ^ 2 / 2 + P.β / 2 * ‖observe g a - target h‖ ^ 2 := by
  rw [running, norm_sq_L2 (observe g a - target h)]
  congr 2
  apply integral_congr_ae
  filter_upwards [res_ae h a] with ξ hξ
  rw [hξ, Real.norm_eq_abs,sq_abs]

theorem Model.running_continuous (h : Model P) :
    Continuous (fun z : H g × U g => running P z.1 z.2) := by
  simp_rw [h.running_eq]
  exact ((continuous_snd.norm.pow 2).div_const _).add
    (continuous_const.mul ((((observe g).continuous.comp continuous_fst).sub
      continuous_const).norm.pow 2))

theorem Model.running_effort (h : Model P) (a : H g) (v : U g) :
    ‖v‖ ^ 2 / 2 ≤ running P a v := by
  rw [h.running_eq]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg h.beta_pos.le zero_le_two) (sq_nonneg _))

theorem Model.running_nonneg (h : Model P) (a : H g) (v : U g) : 0 ≤ running P a v :=
  (div_nonneg (sq_nonneg _) zero_le_two).trans (h.running_effort a v)

theorem Model.cost_nonneg (h : Model P) (T : ℝ) (u : Input g) (y : Path g) :
    0 ≤ cost P T u y :=
  integral_nonneg fun t => h.running_nonneg (y t) (u t)

theorem Heat.running_integrable (hy : Heat P T x u y) (h : Model P) :
    Integrable (fun t => running P (y t) (u t)) (dt 0 T) := by
  simp_rw [h.running_eq]
  apply ((norm_sq_integrable hy.2.1).div_const _).add
  apply Integrable.const_mul
  exact (((observe g).continuous.comp_continuousOn hy.2.2.1).sub continuousOn_const
    |>.norm.pow 2).integrableOn_Icc

theorem Heat.effort_le (hy : Heat P T x u y) (h : Model P) :
    (∫ t, ‖u t‖ ^ 2 ∂dt 0 T) ≤ 2 * cost P T u y := by
  have hi := integral_mono ((norm_sq_integrable hy.2.1).div_const 2)
    (hy.running_integrable h) (fun _ => h.running_effort _ _)
  rw [integral_div] at hi
  exact (div_le_iff₀' two_pos).mp hi

theorem zero_horizon (P : Problem g) (x : H g) (u : Input g) (y : Path g) :
    Heat P 0 x u y ↔ y 0 = x := by
  refine ⟨fun h => h.2.2.2.1, fun h => ?_⟩
  refine ⟨le_rfl, ?_, ?_, h, fun s hs ht => (hs.not_ge ht.le).elim⟩
  · rw [dt_same]
    exact MemLp.zero.ae_eq (by simp [EventuallyEq])
  · simp [continuousOn_singleton]

theorem cost_zero_time (P : Problem g) (u : Input g) (y : Path g) : cost P 0 u y = 0 := by
  simp [cost, dt_same]

theorem value_zero_time (P : Problem g) (x : H g) : value P 0 x = 0 := by
  have h : costs P 0 x = {0} := by
    ext c
    constructor
    · rintro ⟨u, y, _, rfl⟩
      exact cost_zero_time P u y
    · intro hc
      refine ⟨0, fun _ => x, (zero_horizon _ _ _ _).mpr rfl, ?_⟩
      rw [cost_zero_time]
      exact hc
  simp [value,h]

theorem Model.costs_bddBelow (h : Model P) (T : ℝ) (x : H g) : BddBelow (costs P T x) := by
  refine ⟨0, ?_⟩
  rintro c ⟨u,y,_,rfl⟩
  exact h.cost_nonneg _ _ _

theorem Heat.value_le (hy : Heat P T x u y) (h : Model P) : value P T x ≤ cost P T u y :=
  csInf_le (h.costs_bddBelow T x) ⟨u,y,hy,rfl⟩

theorem Optimal.least (ho : Optimal P T x u y) : IsLeast (costs P T x) (cost P T u y) := by
  refine ⟨⟨u,y,ho.1,rfl⟩,?_⟩
  rintro c ⟨v,z,hz,rfl⟩
  exact ho.2 v z hz

theorem Optimal.cost_eq (ho : Optimal P T x u y) : cost P T u y = value P T x :=
  ho.least.csInf_eq.symm

theorem Heat.optimal_iff (hy : Heat P T x u y) (h : Model P) :
    Optimal P T x u y ↔ cost P T u y = value P T x :=
  ⟨Optimal.cost_eq,fun he => ⟨hy,fun _ _ hz => he.le.trans (hz.value_le h)⟩⟩

end HeatSelection
