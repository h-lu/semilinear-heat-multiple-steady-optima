module

public import HeatProof.HeatSmoothing

/-!
# Measure of time outside a state tube on composed and shifted arcs
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}

variable {K : Set (H g)} {η δ : ℝ}

theorem dt_add (hab : a ≤ b) (hbt : b ≤ t) : dt a b + dt b t = dt a t := by
  unfold dt
  simp only [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [← Measure.restrict_union (show Disjoint (Ioc a b) (Ioc b t) from
    disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hab hbt]

theorem outside_meas (K : Set (H g)) (η a b : ℝ) (y : Path g) :
    outside K η a b y = (dt a b).real {r | ∀ c ∈ K, η ≤ dist (y r) c} := by
  rw [outside,dt,Measure.real_def,Measure.real_def,Measure.restrict_apply' measurableSet_Icc,
    inter_comm]
  rfl

theorem outside_nonneg (K : Set (H g)) (η a b : ℝ) (y : Path g) : 0 ≤ outside K η a b y :=
  measureReal_nonneg

theorem outside_le (K : Set (H g)) (η : ℝ) (y : Path g) (h : a ≤ b) :
    outside K η a b y ≤ b-a := by
  rw [outside_meas,← dt_univ h]
  exact measureReal_mono (subset_univ _)

theorem outside_mono (K : Set (H g)) (η : ℝ) (y : Path g) (ha : s ≤ a) (hb : b ≤ t) :
    outside K η a b y ≤ outside K η s t y := by
  simp only [outside_meas,Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (dt_mono ha hb _)

theorem outside_all (K : Set (H g)) (η : ℝ) (y : Path g) (h : a ≤ b)
    (hy : ∀ r ∈ Icc a b, ∀ c ∈ K, η ≤ dist (y r) c) :
    outside K η a b y = b-a := by
  unfold outside
  rw [Set.sep_eq_self_iff_mem_true.mpr hy]
  exact Real.volume_real_Icc_of_le h

theorem outside_congr (K : Set (H g)) (η : ℝ) (he : EqOn y z (Icc a b)) :
    outside K η a b y = outside K η a b z := by
  unfold outside
  congr 1
  ext r
  exact and_congr_right fun hr => by rw [he hr]

theorem outside_transfer (K : Set (H g)) (η : ℝ) (h : ∀ r ∈ Icc a b, dist (y r) (z r) ≤ δ) :
    outside K (η+δ) a b y ≤ outside K η a b z := by
  rw [outside_meas,outside_meas,Measure.real_def,Measure.real_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  unfold dt
  rw [Measure.restrict_apply' measurableSet_Icc,Measure.restrict_apply' measurableSet_Icc]
  apply measure_mono
  rintro r ⟨hr,ht⟩
  exact ⟨fun c hc => by linarith only [hr c hc,h r ht,dist_triangle (y r) (z r) c],ht⟩

theorem outside_add (K : Set (H g)) (η : ℝ) (y : Path g) (ha : a ≤ b) (hb : b ≤ t) :
    outside K η a b y + outside K η b t y = outside K η a t y := by
  rw [outside_meas,outside_meas,outside_meas,← measureReal_add_apply,dt_add ha hb]

theorem outside_offset (K : Set (H g)) (η : ℝ) (y : Path g) (a b : ℝ) :
    outside K η 0 (b-a) (offset a y) = outside K η a b y := by
  have hm : MeasurableEmbedding (fun r : ℝ => a+r) := (MeasurableEquiv.addLeft a).measurableEmbedding
  rw [outside_meas,outside_meas,← (dt_offset_zero a b).map_eq,Measure.real_def,
    Measure.real_def,hm.map_apply]
  rfl

theorem outside_after (K : Set (H g)) (η : ℝ) (y : Path g) (a b : ℝ) :
    outside K η 0 b (offset a y) = outside K η a (a+b) y := by
  simpa using outside_offset K η y a (a+b)

theorem outside_join (K : Set (H g)) (η : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : y a = z 0) :
    outside K η 0 (a+b) (joinAt a y z) = outside K η 0 a y + outside K η 0 b z := by
  rw [← outside_add K η _ ha (le_add_of_nonneg_right hb),outside_congr K η join_left,
    ← outside_after,outside_congr K η (join_right he hb)]

end HeatSelection
