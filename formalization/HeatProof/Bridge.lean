module

public import HeatProof.Tight

/-!
# A nearly calibrated segment with its two ends near the critical set
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}
variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs q : ℕ → ℝ}
variable {W : H g → ℝ} {δ : ℝ}

variable {K : Set (H g)} {η : ℝ} {p r l : ℕ → ℝ}

private structure Excursion (P : Problem g) (W : H g → ℝ) (K : Set (H g)) (S η δ : ℝ) where
  T : ℝ
  X : H g
  U : Input g
  Y : Path g
  a : H g
  b : H g
  p : ℝ
  duration : 1 ≤ T
  heat : Heat P T X U Y
  bound : StateBound Y T S
  small : defect P W U Y 0 T ≤ δ
  left : a ∈ critical P
  right : b ∈ critical P
  atCut : Y p ∈ K
  time : p ∈ Icc 0 T
  far : η ≤ Metric.infDist (Y p) (wells P)
  start : dist X a < δ
  finish : dist (Y T) b < δ

theorem GlobalTests.bridge (gt : GlobalTests P) (hp : Model P) (h : ValueLimit P W)
    (S : ℝ) (hk : IsCompact K) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g}, 1 ≤ T → Heat P T x u y →
      StateBound y T S → defect P W u y 0 T ≤ δ →
      ∀ a ∈ critical P, dist x a < δ → ∀ b ∈ critical P, dist (y T) b < δ →
      ∀ t ∈ Icc 0 T, y t ∈ K → Metric.infDist (y t) (wells P) < η := by
  by_contra! hn
  have contra (n : ℕ) : Nonempty (Excursion P W K S η (Interpolation.mesh n)) := by
    obtain ⟨t,x,u,y,hl,hy,hs,hd,a,ha,hx,b,hb,hc,p,ht,hm,he⟩ :=
      hn _ (Interpolation.mesh_pos n)
    exact ⟨⟨t,x,u,y,a,b,p,hl,hy,hs,hd,ha,hb,hm,ht,he,hx,hc⟩⟩
  suffices ∀ j : ∀ n, Excursion P W K S η (Interpolation.mesh n), False from
    this (fun n => Classical.choice (contra n))
  intro j
  let T n := (j n).T
  let X n := (j n).X
  let U n := (j n).U
  let Y n := (j n).Y
  let a n := (j n).a
  let b n := (j n).b
  let p n := (j n).p
  have hk' := hp.critical_compact.prod (hp.critical_compact.prod hk)
  obtain ⟨⟨x,c,m₀⟩,⟨hx,hc,_⟩,σ,hσ,h₁⟩ := hk'.tendsto_subseq
    (x := fun n => (a n,b n,Y n (p n))) (fun n => ⟨(j n).left,(j n).right,(j n).atCut⟩)
  have hq := Interpolation.mesh_tendsto.comp hσ.tendsto_atTop
  have hx' : Tendsto (a ∘ σ) atTop (𝓝 x) := h₁.fst_nhds
  have hc' : Tendsto (b ∘ σ) atTop (𝓝 c) := h₁.snd_nhds.fst_nhds
  have h₂ : Tendsto (X ∘ σ) atTop (𝓝 x) := by
    apply hx'.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hq
    rw [dist_comm]
    exact (j (σ n)).start.le
  have h₃ : Tendsto (fun n => Y (σ n) (T (σ n))) atTop (𝓝 c) := by
    apply hc'.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hq
    rw [dist_comm]
    exact (j (σ n)).finish.le
  have h₄ : Tendsto (fun n => Y (σ n) (p (σ n))) atTop (𝓝 m₀) := h₁.snd_nhds.snd_nhds
  have hi := h.excess_limit hp (X := X ∘ σ) (V := U ∘ σ) (Y := Y ∘ σ) (Durs := T ∘ σ)
    (fun n => (j (σ n)).heat) h₂ h₃ hq (fun n => (j (σ n)).small)
  have heq := gt.same hp h hx hc (X := X ∘ σ) (V := U ∘ σ) (Y := Y ∘ σ) (Durs := T ∘ σ)
    (fun n => (j (σ n)).heat) (fun n => (j (σ n)).bound) h₂ h₃ hi
  change x = c at heq
  subst c
  rw [sub_self] at hi
  have h₅ := hp.phase_limit (X := X ∘ σ) (V := U ∘ σ) (Y := Y ∘ σ) (Durs := T ∘ σ) (p := p ∘ σ)
    (fun n => (j (σ n)).heat) (fun n => (j (σ n)).bound) (fun n => (j (σ n)).duration) h₂ h₃ hi (fun n => (j (σ n)).time) h₄
  rw [gt.1.2] at h₅
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp h₄ η hη).exists
  exact (((j (σ n)).far).trans (Metric.infDist_le_dist_of_mem h₅)).not_gt hn'

end HeatSelection
