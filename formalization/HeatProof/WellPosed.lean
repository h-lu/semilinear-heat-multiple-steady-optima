module

public import HeatProof.HeatCompact

/-!
# Attainment with free terminal state and all of the well-posedness clause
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

def track (hp : Model P) (y : Path g) (t : ℝ) := observe g (y t) - target hp

theorem track_mem (hp : Model P) (hy : ContinuousOn y (Icc 0 T)) :
    MemLp (track hp y) 2 (dt 0 T) :=
  dt_memLp (((observe g).continuous.comp_continuousOn hy).sub continuousOn_const) _

theorem track_limit (hp : Model P) (hl : TendstoUniformlyOn Y y atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun k => track hp (Y k)) (track hp y) atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε] with k hk t ht
  simp only [track,dist_eq_norm,sub_sub_sub_cancel_right,← map_sub]
  exact (observe_le _).trans_lt (by rw [← dist_eq_norm]; exact hk t ht)

theorem Heat.cost_norm (hy : Heat P T x u y) (hp : Model P) :
    cost P T u y = ‖hy.2.1.toLp _‖^2 / 2 +
      P.β/2 * ‖(track_mem hp hy.2.2.1).toLp _‖^2 := by
  rw [norm_sq_toLp,norm_sq_toLp,← integral_div,← integral_const_mul,
    ← integral_add ((norm_sq_integrable hy.2.1).div_const 2)
      ((norm_sq_integrable (track_mem hp hy.2.2.1)).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun _ => hp.running_eq _ _)

theorem Heat.limit_cost (hp : Model P) (hy : ∀ k, Heat P T (X k) (V k) (Y k))
    (hz : Heat P T x (⇑b) y) (hw : WeakLimit (fun k => (hy k).2.1.toLp _) b)
    (hl : TendstoUniformlyOn Y y atTop (Icc 0 T))
    (hc : Tendsto (fun k => cost P T (V k) (Y k)) atTop (𝓝 C)) :
    cost P T (⇑b) y ≤ C ∧ (C ≤ cost P T (⇑b) y →
      Tendsto (fun k => (hy k).2.1.toLp _) atTop (𝓝 b)) := by
  have hh := uniform_time_limit (fun n => track_mem hp (hy n).2.2.1)
    (track_mem hp hz.2.2.1) (track_limit hp hl)
  rw [hz.cost_norm hp,Lp.toLp_coeFn]
  exact hw.quadratic ((hh.norm.pow 2).const_mul _) (hc.congr (fun k => (hy k).cost_norm hp))

theorem Model.costs_nonempty (hp : Model P) (ht : 0 ≤ T) (x : H g) :
    (costs P T x).Nonempty := by
  obtain ⟨y,hy,_⟩ := hp.heat_exists ht x (u := 0) MemLp.zero
  exact ⟨_,_,y,hy,rfl⟩

theorem Model.value_glb (hp : Model P) (ht : 0 ≤ T) (x : H g) :
    IsGLB (costs P T x) (value P T x) :=
  isGLB_csInf (hp.costs_nonempty ht x) (hp.costs_bddBelow T x)

theorem Model.minimizing_subseq (hp : Model P) (hy : ∀ k, Heat P T (X k) (V k) (Y k))
    (hx : Tendsto X atTop (𝓝 x))
    (hl : Tendsto (fun k => cost P T (V k) (Y k)) atTop (𝓝 (value P T x))) :
    ∃ (b : L2time 0 T (U g)) (y : Path g), Optimal P T x (⇑b) y ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto ((fun k => (hy k).2.1.toLp _) ∘ σ) atTop (𝓝 b) ∧
      TendstoUniformlyOn (Y ∘ σ) y atTop (Icc 0 T) := by
  obtain ⟨C,hC⟩ := hl.bddAbove_range
  obtain ⟨b,y,hz,σ,hσ,hw,hu⟩ := Heat.cost_subseq hp hy hx
    (C := C) (fun k => hC (mem_range_self k))
  obtain ⟨hc,hb⟩ := Heat.limit_cost (X := X ∘ σ) (V := V ∘ σ)
    hp (fun k => hy (σ k)) hz hw hu (hl.comp hσ.tendsto_atTop)
  exact ⟨b,y,(hz.optimal_iff hp).mpr (hc.antisymm (hz.value_le hp)),
    σ,hσ,hb (hz.value_le hp),hu⟩

theorem Model.optimal_exists (hp : Model P) (ht : 0 ≤ T) (x : H g) :
    ∃ u y, Optimal P T x u y ∧ cost P T u y = value P T x := by
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp
    ((hp.value_glb ht x).mem_closure (hp.costs_nonempty ht x))
  choose v y hy he using hw
  obtain ⟨b,z,hz,_⟩ := hp.minimizing_subseq hy tendsto_const_nhds (hl.congr he)
  exact ⟨_,z,hz,hz.cost_eq⟩

/-- The first conjunct of the reviewed Theorem 1.1. -/
theorem Model.wellPosed (hp : Model P) : WellPosed P :=
  ⟨hp.res_integrable, fun _ ht a => ⟨fun _ hu => hp.heat_exists ht a hu,
    fun _ _ hy => hy.running_integrable hp,hp.optimal_exists ht a⟩,
    hp.steady_exists,fun _ _ _ hu hv => hu.input_unique hv hp.geometry,
    hp.m_least,hp.wells_nonempty,hp.wells_compact,
    fun _ hL _ hu => hp.loop_exists hL hu,hp.means_nonempty,hp.rho_glb,hp.rho_le_m⟩

end HeatSelection
