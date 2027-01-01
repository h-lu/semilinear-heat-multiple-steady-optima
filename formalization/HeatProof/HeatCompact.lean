module

public import HeatProof.HeatLimit
public import HeatProof.Stationary

/-!
# Weak control limits and compactness of the associated heat responses
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {T C : ℝ} {x : H g} {u : Input g} {y : Path g}
    {X : ℕ → H g} {V : ℕ → Input g} {Y : ℕ → Path g}
    {B : ℕ → L2time 0 T (U g)} {b : L2time 0 T (U g)}

theorem Heat.approximate (hy : Heat P T x u y) (hp : Model P) (k : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (z : Path g), k ≤ n ∧
      RegularPath hp (Interpolation.mesh_pos n) T x (force hp.geometry u) z ∧
      ∀ t ∈ Icc 0 T, dist (y t) (z t) < η := by
  obtain ⟨w,hw,v,σ,hv,hσ,hl⟩ := regular_mesh hp hy.1 x hy.2.1
  obtain ⟨j,hj,h⟩ := ((hσ.tendsto_atTop.eventually (eventually_ge_atTop k)).and
    (Metric.tendstoUniformlyOn_iff.mp hl η hη)).exists
  refine ⟨σ j,v (σ j),hj,hv _,fun t ht => ?_⟩
  rw [hy.unique hw hp EventuallyEq.rfl ht]
  exact h _ ht

theorem Heat.weak_subseq_fixed (hp : Model P) (hy : ∀ k, Heat P T x (V k) (Y k))
    (hb : ∀ k, ⇑(B k) =ᵐ[dt 0 T] V k) (hB : WeakLimit B b) :
    ∃ z, Heat P T x (⇑b) z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 T) := by
  choose n v hn hv he using fun k => (hy k).approximate hp k (Interpolation.mesh_pos k)
  have h1 (k : ℕ) : Interpolation.mesh (n k) ≤ 1 := div_le_self zero_le_one (by simp)
  have hm : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hq := hm.comp (tendsto_atTop_mono hn tendsto_id)
  let L := (inject hp.geometry).toContinuousLinearMap
  have hL := hB.map (L.compLpL 2 (dt 0 T))
  have hev : L.compLpL 2 (dt 0 T) b =
      (force_mem hp.geometry (Lp.memLp b)).toLp _ :=
    Lp.ext ((L.coeFn_compLpL b).trans (MemLp.coeFn_toLp _).symm)
  rw [hev] at hL
  have ht (k : ℕ) : ⇑(L.compLpL 2 (dt 0 T) (B k)) =ᵐ[dt 0 T] force hp.geometry (V k) :=
    (L.coeFn_compLpL (B k)).trans ((hb k).fun_comp L)
  obtain ⟨z,hz,σ,hσ,hl⟩ := regular_heat_subseq hv h1 hq (Lp.memLp b) ht hL
  refine ⟨z,hz,σ,hσ,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (ε/2) (half_pos hε),
    (hm.comp hσ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))] with j hj hmj t ht
  exact lt_of_le_of_lt (dist_triangle_right _ _ (v (σ j) t)) (add_halves ε ▸
    add_lt_add (hj t ht) ((he _ t ht).trans hmj) : _ < ε)

theorem Heat.nonexpansive {a : H g} {z : Path g} (hy : Heat P T x u y)
    (hz : Heat P T a u z) (hp : Model P) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (y t) (z t) ≤ dist x a :=
  (hy.contract hz hp ht EventuallyEq.rfl).trans
    (mul_le_of_le_one_left dist_nonneg (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (gap_pos hp.geometry).le ht.1))))

theorem Heat.weak_subseq (hp : Model P) (hy : ∀ k, Heat P T (X k) (V k) (Y k))
    (hx : Tendsto X atTop (𝓝 x))
    (hb : ∀ k, ⇑(B k) =ᵐ[dt 0 T] V k) (hB : WeakLimit B b) :
    ∃ z, Heat P T x (⇑b) z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 T) := by
  choose v hv _ using fun k => hp.heat_exists (hy k).1 x (hy k).2.1
  obtain ⟨z,hz,σ,hσ,hl⟩ := Heat.weak_subseq_fixed hp hv hb hB
  refine ⟨z,hz,σ,hσ,Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (hx.comp hσ.tendsto_atTop) (ε/2) (half_pos hε)] with j hj hxj t ht
  apply lt_of_le_of_lt (dist_triangle_right _ _ (v (σ j) t))
  exact (add_lt_add (hj t ht) (((hy _).nonexpansive (hv _) hp ht).trans_lt hxj)).trans_eq
    (add_halves ε)

theorem Heat.cost_subseq (hp : Model P) (hy : ∀ k, Heat P T (X k) (V k) (Y k))
    (hx : Tendsto X atTop (𝓝 x)) (hc : ∀ k, cost P T (V k) (Y k) ≤ C) :
    ∃ (b : L2time 0 T (U g)) (z : Path g), Heat P T x (⇑b) z ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      WeakLimit ((fun k => (hy k).2.1.toLp _) ∘ σ) b ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 T) := by
  have h (k : ℕ) : ‖(hy k).2.1.toLp _‖ ≤ Real.sqrt (2*C) := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_toLp]
    exact ((hy k).effort_le hp).trans (mul_le_mul_of_nonneg_left (hc k) zero_le_two)
  obtain ⟨b,σ,hσ,hb⟩ := HeatSelection.weak_subseq h
  obtain ⟨z,hz,τ,hτ,hl⟩ := Heat.weak_subseq (V := V ∘ σ) (Y := Y ∘ σ)
    hp (fun k => hy (σ k)) (hx.comp hσ.tendsto_atTop) (fun k => (hy _).2.1.coeFn_toLp) hb
  exact ⟨b,z,hz,σ ∘ τ,hσ.comp hτ,hb.subseq hτ,hl⟩

end HeatSelection
