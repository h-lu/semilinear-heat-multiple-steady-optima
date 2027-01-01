module

public import HeatProof.Tracking

/-!
# A connected path in finitely many separated open tubes
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}

theorem well_separation {W : Set (H g)} (hw : W.Finite) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ a ∈ W, ∀ b ∈ W, a ≠ b → 2*η ≤ dist a b := by
  refine (eventually_all_finite hw).mpr fun a ha => (eventually_all_finite hw).mpr fun b hb => ?_
  by_cases h : a = b
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (dist_pos.mpr h)))]
    with t ht
  exact fun _ => by linarith only [mem_Iio.mp ht]

theorem single_tube {W : Set (H g)} (hw : W.Nonempty)
    (hη : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → 2*η ≤ dist a b)
    (hc : ContinuousOn y (Icc s T)) (hy : ∀ t ∈ Icc s T, Metric.infDist (y t) W < η) :
    ∃ a ∈ W, ∀ t ∈ Icc s T, dist (y t) a < η := by
  by_cases ht : s ≤ T
  · have hs := left_mem_Icc.mpr ht
    obtain ⟨a,ha,h⟩ := (Metric.infDist_lt_iff hw).mp (hy s hs)
    refine ⟨a,ha,fun t h' => ?_⟩
    by_contra! he
    obtain ⟨r,hr,hr'⟩ := isPreconnected_Icc.intermediate_value hs h'
      (show ContinuousOn (fun r => dist (y r) a) (Icc s T) from by
        simp only [dist_eq_norm]
        exact (hc.sub continuousOn_const).norm) (show η ∈ Icc (dist (y s) a) (dist (y t) a)
        from ⟨h.le,he⟩)
    obtain ⟨b,hb,h₁⟩ := (Metric.infDist_lt_iff hw).mp (hy r hr)
    change dist (y r) a = η at hr'
    have hne : a ≠ b := by rintro rfl;exact h₁.ne hr'
    have h₂ := (hη a ha b hb hne).trans (dist_triangle a (y r) b)
    rw [dist_comm a,hr'] at h₂
    linarith only [h₁,h₂]
  obtain ⟨a,ha⟩ := hw
  exact ⟨a,ha,fun _ h' => (ht (h'.1.trans h'.2)).elim⟩

theorem layers_mono {A ν : ℝ} (hK : 0 ≤ K) (ha : K ≤ A) (hν : ν ≤ μ)
    (ht : t ∈ Icc s T) : layers K μ s T t ≤ layers A ν s T t := by
  exact mul_le_mul ha
    (add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hν)
      (sub_nonneg.mpr ht.1))) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hν)
        (sub_nonneg.mpr ht.2)))) (shell_pos _ _ _ _).le (hK.trans ha)

theorem AtWell.mono {A ν : ℝ} (h : AtWell P T u y a K μ)
    (hK : 0 ≤ K) (ha : K ≤ A) (hν : ν ≤ μ) : AtWell P T u y a A ν := by
  obtain ⟨p,w,hp,hw,c,b,ht,hh⟩ := h
  exact ⟨p,w,hp,hw,c,b,ht,fun t h' =>
    (hh t h').trans (ENNReal.ofReal_le_ofReal (layers_mono hK ha hν h'))⟩

end HeatSelection
