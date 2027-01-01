module

public import HeatProof.Smoothing
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Uniform subsequences of continuous state paths
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Closure

variable {X : Type} [MetricSpace X]

theorem compact_closure_of_subseq {S : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ S) →
      ∃ a, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 a)) :
    IsCompact (closure S) := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  choose y hy hd using fun n => Metric.mem_closure_iff.mp (hu n)
    (1 / ((n:ℝ)+1)) (by positivity)
  obtain ⟨a,σ,hσ,ha⟩ := h y hy
  refine ⟨a,isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun n =>
    subset_closure (hy _)),σ,hσ,ha.congr_dist ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm _ _).le.trans (hd (σ n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)

end Closure

section Ascoli

variable {X E : Type} [MetricSpace X] [CompactSpace X] [MetricSpace E] [CompleteSpace E]

theorem ascoli_subseq (f : ℕ → C(X,E))
    (he : UniformEquicontinuous (fun n => ⇑(f n)))
    (hp : ∀ x, ∃ K : Set E, IsCompact K ∧ ∀ n, f n x ∈ K) :
    ∃ z : C(X,E), ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (f ∘ σ) atTop (𝓝 z) := by
  have hc : ⋃₀ {K : Set X | IsCompact K} = univ :=
    eq_univ_of_forall fun x => mem_sUnion.mpr ⟨{x},isCompact_singleton,mem_singleton x⟩
  have ht := UniformOnFun.t2Space_of_covering (β := E) hc
  have hb : Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := X) (β := E)) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hK : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := fun z : C(X,E) => ⇑z)
      (𝔖 := {K | IsCompact K}) (fun _ h => h) hb
    · intro K _
      let σ : range f → ℕ := fun i => i.property.choose
      have hσ : ∀ i : range f, f (σ i) = i.val := fun i => i.property.choose_spec
      have he' := (he.equicontinuous.comp σ).equicontinuousOn K
      simpa only [Function.comp_def,hσ] using he'
    · intro _ _ x _
      obtain ⟨Q,hQ,hq⟩ := hp x
      exact ⟨Q,hQ,by rintro _ ⟨n,rfl⟩;exact hq n⟩
  obtain ⟨a,_,σ,hσ,ha⟩ := hK.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨a,σ,hσ,ha⟩

end Ascoli

theorem path_subseq {T : ℝ} (hT : 0 ≤ T) (f : ℕ → Path g)
    (hc : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      dist s t < δ → ∀ n, dist (f n s) (f n t) < ε)
    (hp : ∀ t ∈ Icc 0 T, ∃ K, IsCompact K ∧ ∀ n, f n t ∈ K) :
    ∃ z : Path g, ContinuousOn z (Icc 0 T) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (f ∘ σ) z atTop (Icc 0 T) := by
  let F : ℕ → C(Icc 0 T,H g) := fun n => ⟨_,(hc n).domRestrict⟩
  have H : UniformEquicontinuous (fun n => ⇑(F n)) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := he ε hε
    exact ⟨δ,hδ,fun s t h => hd s s.property t t.property h⟩
  obtain ⟨z,σ,hσ,hz⟩ := ascoli_subseq F H (fun t => hp t t.property)
  refine ⟨IccExtend hT z,(z.continuous.comp continuous_projIcc).continuousOn,σ,hσ,?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe,
    show IccExtend hT z ∘ (Subtype.val : Icc 0 T → ℝ) = ⇑z from
      funext fun x => IccExtend_of_mem hT z x.property]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hz

end HeatSelection
