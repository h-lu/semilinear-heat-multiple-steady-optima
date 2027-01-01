module

public import HeatProof.UniformWalls

/-!
# All nonzero minimizing triples, uniformly in the range of parameters
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


def ForSmall (Q : D.Well → Prop) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ w : D.Well, w.ε < ε₀ → Q w

theorem forSmall {Q : D.Well → Prop} (h : ∀ v : ℕ → D.Well,
    AxisLimit v (-D.first) → ∀ᶠ n in atTop, Q (v n)) : ForSmall Q := by
  by_contra hn
  unfold ForSmall at hn
  push Not at hn
  choose w hw ht using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have hs : Small w := squeeze_zero (fun n => (w n).ep.le) (fun n => (hw n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u,σ,_,hp⟩ := hs.axis_limit
  obtain ⟨n,hq⟩ := (h (w ∘ σ) (hp.minus ▸ hp)).exists
  exact ht (σ n) hq

theorem ForSmall.and {Q P : D.Well → Prop} (hq : ForSmall Q) (hp : ForSmall P) :
    ForSmall (fun w => Q w ∧ P w) := by
  obtain ⟨ε,hε,h⟩ := hq
  obtain ⟨δ,hδ,h'⟩ := hp
  exact ⟨min ε δ,lt_min hε hδ,fun w hw =>
    ⟨h w (lt_min_iff.mp hw).1,h' w (lt_min_iff.mp hw).2⟩⟩

theorem ForSmall.on_seq {Q : D.Well → Prop} (hq : ForSmall Q) (hs : Small w) :
    ∀ᶠ n in atTop, Q (w n) := by
  obtain ⟨δ,hδ,h⟩ := hq
  exact ((show Tendsto (fun n => (w n).ε) atTop (𝓝 0) from hs).eventually
    (gt_mem_nhds hδ)).mono fun n hn => h _ hn

theorem bounds_fit (b : Bounds D) : ForSmall (fun w => b.Fits w) :=
  forSmall fun _ h => h.fits b

theorem negative_small (D : Datum g) {K : ℝ} (hK : 0 < K) :
    ForSmall (D := D) (fun w => Negative w.a ∧
      ∃ k, 0 ≤ k ∧ k < K ∧ BoundedBy w.a k) := by
  obtain ⟨b⟩ := D.bounds
  exact forSmall fun _ h => ((h.fits b).mono fun _ he => he.negative).and (h.radius hK)

theorem amplitude_small (D : Datum g) {η : ℝ} (hη : 0 < η) :
    ForSmall (D := D) (fun w => |w.d/w.ε - D.amplitude| < η) := by
  exact forSmall fun _ h => (Metric.tendsto_nhds.mp h.amplitude η hη).mono
    fun _ he => by rwa [Real.dist_eq] at he

end Datum
end HeatSelection.Switch
