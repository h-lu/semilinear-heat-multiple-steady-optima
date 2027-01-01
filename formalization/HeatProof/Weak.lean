module

public import HeatProof.Inverse
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak subsequences in the real Hilbert spaces of states and controls

The argument first passes to the closed span of the given sequence.
This avoids any assumption about separability of an ambient measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection



open InnerProductSpace TopologicalSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b : E} {u v : ℕ → E} {R : ℝ}

def WeakLimit (u : ℕ → E) (a : E) : Prop :=
  ∀ b : E, Tendsto (fun k => ⟪u k,b⟫_ℝ) atTop (𝓝 ⟪a,b⟫_ℝ)

theorem WeakLimit.subseq (h : WeakLimit u a) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    WeakLimit (u ∘ σ) a := fun b => (h b).comp hσ.tendsto_atTop

theorem weak_of_strong (h : Tendsto u atTop (𝓝 a)) : WeakLimit u a :=
  fun _ => h.inner tendsto_const_nhds

theorem WeakLimit.sub (h : WeakLimit u a) (h' : WeakLimit v b) : WeakLimit (u-v) (a-b) := by
  intro x
  simp only [Pi.sub_apply,inner_sub_left]
  exact (h x).sub (h' x)

theorem WeakLimit.unique (h : WeakLimit u a) (h' : WeakLimit u b) : a = b := by
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℝ),inner_sub_left]
  exact sub_eq_zero.mpr (tendsto_nhds_unique (h _) (h' _))

theorem WeakLimit.norm_le (h : WeakLimit u a) (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ‖a‖ ≤ R := by
  have hR : 0 ≤ R := by
    obtain ⟨k,hk⟩ := hb.exists
    exact (norm_nonneg _).trans hk
  rcases (norm_nonneg a).eq_or_lt with ha|ha
  · exact ha ▸ hR
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [← sq, ← real_inner_self_eq_norm_sq]
  apply le_of_tendsto (h a)
  filter_upwards [hb] with n hn using
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right hn ha.le)

variable [CompleteSpace E]

theorem WeakLimit.map [CompleteSpace F] (h : WeakLimit u a) (L : E →L[ℝ] F) :
    WeakLimit (L ∘ u) (L a) := by
  intro b
  simp only [Function.comp_apply,← ContinuousLinearMap.adjoint_inner_right]
  exact h _

theorem weak_subseq_separable [SeparableSpace E] (hu : ∀ k, ‖u k‖ ≤ R) :
    ∃ a : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ WeakLimit (u ∘ σ) a := by
  let y := fun k => StrongDual.toWeakDual (toDual ℝ E (u k))
  have hy : ∀ k, y k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:StrongDual ℝ E) R := by
    intro k
    change toDual ℝ E (u k) ∈ Metric.closedBall 0 R
    rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
    exact hu k
  obtain ⟨l,_,σ,hσ,hl⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 R hy
  refine ⟨(toDual ℝ E).symm (WeakDual.toStrongDual l),σ,hσ,fun b => ?_⟩
  rw [toDual_symm_apply]
  exact ((WeakDual.eval_continuous b).tendsto l).comp hl

theorem weak_subseq (hu : ∀ k, ‖u k‖ ≤ R) :
    ∃ a : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ WeakLimit (u ∘ σ) a := by
  let M := Submodule.span ℝ (range u)
  let K := M.topologicalClosure
  have hs : IsSeparable (K : Set E) := ((countable_range u).isSeparable.span (R := ℝ)).closure
  let : SeparableSpace K := hs.separableSpace
  have : IsClosed (K : Set E) := M.isClosed_topologicalClosure
  let : CompleteSpace K := IsClosed.completeSpace_coe
  let x : ℕ → K := fun k => ⟨u k,M.le_topologicalClosure (Submodule.subset_span (mem_range_self k))⟩
  obtain ⟨a,σ,hσ,h⟩ := weak_subseq_separable (u := x) (R := R) hu
  exact ⟨a,σ,hσ,h.map K.subtypeL⟩

end HeatSelection
