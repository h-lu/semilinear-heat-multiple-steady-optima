module

public import HeatProof.BalanceLimit

/-!
# Passage to the limit on each positive time segment
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {hp : Model P} {T M : ℝ} {x : H g}
    {q : ℕ → ℝ} {he : ∀ k, 0 < q k} {W y : ℕ → Path g}

section Time

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} {u : ℕ → ℝ → E} {v : ℝ → E}

omit [InnerProductSpace ℝ E] in
theorem uniform_subseq (hu : TendstoUniformlyOn u v atTop (Icc s T)) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) : TendstoUniformlyOn (u ∘ σ) v atTop (Icc s T) :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hδ =>
    hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hu _ hδ)

theorem class_restrict (hu : MemLp v 2 (dt 0 T)) (hs : 0 ≤ s) :
    segment E hs (le_refl T) (hu.toLp v) =
      (hu.mono_measure (dt_mono hs (le_refl T))).toLp v := by
  apply Lp.ext
  exact (segment_ae _ _ _).trans (((hu.coeFn_toLp).filter_mono (ae_mono (dt_mono hs le_rfl))).trans
    (MemLp.coeFn_toLp _).symm)

theorem class_bound [CompleteSpace E] {V : ℕ → L2time s T E} {a : L2time s T E}
    (hw : WeakLimit V a) (he : ∀ n, ⇑(V n) =ᵐ[dt s T] u n) :
    ∃ C : ℝ, ∀ n, (∫ t, ‖u n t‖^2 ∂dt s T) ≤ C := by
  obtain ⟨C,hC⟩ := hw.bounded
  refine ⟨C^2,fun n => ?_⟩
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2)
  rw [norm_sq_L2]
  exact le_of_eq (integral_congr_ae ((he n).symm.mono fun _ h => congrArg (fun a : E => ‖a‖^2) h))

theorem weak_smul_zero [CompleteSpace E] {U : ℕ → E} {b : E}
    (hw : WeakLimit U b) (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun k => q k • U k) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hw.bounded
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun k => ‖q k‖ * C) atTop (𝓝 0) := by simpa using hq.norm.mul_const C
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro k
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)

end Time

theorem regular_segment_limit (hy : ∀ k, RegularPath hp (he k) T x (W k) (y k))
    (hq : Tendsto q atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) (ht : s ≤ T)
    {z w : Path g} (hz : ContinuousOn z (Icc s T)) (hw : MemLp w 2 (dt s T))
    (hl : TendstoUniformlyOn y z atTop (Icc s T))
    (B V : ℕ → L2time s T (H g)) (hb : ∀ k, ⇑(B k) =ᵐ[dt s T] W k)
    (hv : ∀ k, ⇑(V k) =ᵐ[dt s T] velocity hp (he k) (W k) (y k))
    (hB : WeakLimit B (hw.toLp w))
    {v : L2time s T (H g)} (hV : WeakLimit V v) : Balance P s T z w := by
  have hm (k : ℕ) := dt_memLp ((hy k).continuous.mono (Icc_subset_Icc hs.le (le_refl T))) 2
  let U := fun k => (hm k).toLp (y k)
  let Z := fun k => U k - q k • (B k - V k)
  have hZ : Tendsto Z atTop (𝓝 ((dt_memLp hz 2).toLp z)) := by
    have h := (uniform_time_limit hm (dt_memLp hz 2) hl).sub
      (weak_smul_zero (hB.sub hV) hq)
    rw [sub_zero] at h
    exact h
  apply balance_from_limits hp ht hw hz (fun _ h => hl.tendsto_at h) hZ hV hB
  · exact fun n => ((hy n).primitive.restrict hs.le le_rfl).congr (hv n).symm
  intro n
  filter_upwards [Lp.coeFn_sub (U n) (q n • (B n - V n)),
    Lp.coeFn_smul (q n) (B n - V n),Lp.coeFn_sub (B n) (V n),
    hb n,hv n,(hm n).coeFn_toLp] with r h1 h2 h3 h4 h5 h6
  have h : B n r - V n r = yosida hp (he n) (y n r) := by
    rw [h4,h5,velocity,Pi.sub_apply,sub_sub_cancel];rfl
  simp only [Z,h1,Pi.sub_apply,h2,Pi.smul_apply,h3,h,U,h6]
  rw [show y n r - q n • yosida hp (he n) (y n r) = resolve hp (he n) (y n r) from
    sub_eq_iff_eq_add.mpr (resolve_add _ _ _).symm]
  exact resolve_graph _ _ _

end HeatSelection
