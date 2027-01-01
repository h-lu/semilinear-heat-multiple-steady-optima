module

public import HeatProof.ResolventLimit

/-!
# Construction of a genuine heat trajectory for each input

The velocity subsequence may be chosen separately on each positive segment.
The continuous limit trajectory has already been fixed on the whole horizon.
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

theorem regular_balance (hy : ∀ k, RegularPath hp (he k) T x (W k) (y k))
    (h1 : ∀ k, q k ≤ 1) (hq : Tendsto q atTop (𝓝 0))
    {z w : Path g} (hz : ContinuousOn z (Icc 0 T)) (hw : MemLp w 2 (dt 0 T))
    (hl : TendstoUniformlyOn y z atTop (Icc 0 T))
    {B : ℕ → L2time 0 T (H g)} (hb : ∀ k, ⇑(B k) =ᵐ[dt 0 T] W k)
    (hB : WeakLimit B (hw.toLp w)) {s : ℝ} (hs : 0 < s) (ht : s ≤ T) :
    Balance P s T z w := by
  obtain ⟨C,hC⟩ := class_bound hB hb
  have hm (n : ℕ) := (hy n).rate.mono_measure (dt_mono hs.le (le_refl T))
  let V := fun n => (hm n).toLp _
  have hVb (n : ℕ) : ‖V n‖ ≤ Real.sqrt (2*smoothBound g x C s+C) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_toLp]
    exact (hy n).rate_le (h1 n) (hC n) hs ht
  obtain ⟨v,σ,hσ,hV⟩ := weak_subseq hVb
  let R := segment (H g) hs.le (le_refl T)
  have hB' := (hB.map R).subseq hσ
  rw [show R (hw.toLp w) = _ from class_restrict hw hs.le] at hB'
  refine regular_segment_limit (y := y ∘ σ) (W := W ∘ σ) (he := fun k => he (σ k))
    (fun k => hy _) (hq.comp hσ.tendsto_atTop) hs ht
    (hz.mono (Icc_subset_Icc hs.le le_rfl)) (hw.mono_measure (dt_mono hs.le le_rfl))
    ((uniform_subseq hl hσ).mono (Icc_subset_Icc hs.le le_rfl))
    ((R ∘ B) ∘ σ) (V ∘ σ) (fun n => ?_) (fun n => (hm _).coeFn_toLp) hB' hV
  exact (segment_ae hs.le (le_refl T) (B (σ n))).trans
    ((hb _).filter_mono (ae_mono (dt_mono hs.le le_rfl)))

theorem regular_heat_subseq (hy : ∀ k, RegularPath hp (he k) T x (W k) (y k))
    (h1 : ∀ k, q k ≤ 1) (hq : Tendsto q atTop (𝓝 0))
    {u : Input g} (hu : MemLp u 2 (dt 0 T))
    {B : ℕ → L2time 0 T (H g)} (hb : ∀ k, ⇑(B k) =ᵐ[dt 0 T] W k)
    (hB : WeakLimit B ((force_mem hp.geometry hu).toLp _)) :
    ∃ z : Path g, Heat P T x u z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (y ∘ σ) z atTop (Icc 0 T) := by
  obtain ⟨C,hC⟩ := class_bound hB hb
  obtain ⟨z,hz,σ,hσ,hl⟩ := regular_compact hy h1 hq hC
  refine ⟨z,(heat_iff_balance hp.geometry).mpr
    ⟨(hy 0).nonneg,hu,hz,?_,fun s hs ht => ?_⟩,σ,hσ,hl⟩
  · exact tendsto_nhds_unique (hl.tendsto_at (left_mem_Icc.mpr (hy 0).nonneg))
      (tendsto_const_nhds.congr fun n => (hy (σ n)).initial.symm)
  · exact regular_balance (W := W ∘ σ) (he := fun n => he (σ n))
      (fun n => hy _) (fun n => h1 _) (hq.comp hσ.tendsto_atTop) hz
      (force_mem hp.geometry hu) hl (fun n => hb (σ n)) (hB.subseq hσ) hs ht.le

theorem regular_mesh (hp : Model P) (ht : 0 ≤ T) (x : H g)
    {u : Input g} (hu : MemLp u 2 (dt 0 T)) :
    ∃ z, Heat P T x u z ∧ ∃ (y : ℕ → Path g) (σ : ℕ → ℕ),
      (∀ n, RegularPath hp (Interpolation.mesh_pos n) T x (force hp.geometry u) (y n)) ∧
      StrictMono σ ∧ TendstoUniformlyOn (y ∘ σ) z atTop (Icc 0 T) := by
  have hw := force_mem hp.geometry hu
  choose y hy using fun n => regular_exists hp (Interpolation.mesh_pos n) ht x hw
  have hm (n : ℕ) : Interpolation.mesh n ≤ 1 := div_le_self zero_le_one (by simp)
  have hl : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z,hz,σ,hσ,h⟩ := regular_heat_subseq hy hm hl hu
    (B := fun _ => hw.toLp _) (fun _ => hw.coeFn_toLp) (weak_of_strong tendsto_const_nhds)
  exact ⟨z,hz,y,σ,hy,hσ,h⟩

theorem Model.heat_exists (hp : Model P) (ht : 0 ≤ T) (x : H g) {u : Input g}
    (hu : MemLp u 2 (dt 0 T)) :
    ∃ y, Heat P T x u y ∧ ∀ z, Heat P T x u z → EqOn z y (Icc 0 T) := by
  obtain ⟨y,hy,_⟩ := regular_mesh hp ht x hu
  exact ⟨y,hy,fun _ hz => hz.unique hy hp EventuallyEq.rfl⟩

theorem Model.loop_exists (hp : Model P) (ht : 0 < T) {u : Input g}
    (hu : MemLp u 2 (dt 0 T)) :
    ∃ y, Loop P T u y ∧ ∀ z, Loop P T u z → EqOn z y (Icc 0 T) := by
  obtain ⟨y,hy⟩ := loop_of_initial_existence hp ht
    (fun x => (hp.heat_exists ht.le x hu).imp (fun _ h => h.1))
  exact ⟨y,hy,fun _ hz => hz.unique hy hp EventuallyEq.rfl⟩

end HeatSelection
