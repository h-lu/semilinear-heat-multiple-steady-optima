module

public import HeatProof.FrequencySequence

/-!
# A single nonpositive direction when no common gap exists
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}

variable {X Y : ℕ → H g} {V W : ℕ → U g} {N : ℕ → ℝ}

theorem Harmonic.weak (hg : Allowed g)
    (h : ∀ n, Harmonic D (N n) (inject hg (V n)) (inject hg (W n)) (X n) (Y n))
    (hn : Tendsto N atTop (𝓝 ν)) (hv : WeakLimit V u) (hw : WeakLimit W v)
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Harmonic D ν (inject hg u) (inject hg v) x y := by
  have h₁ := weak_of_strong (((D.Q.continuous.tendsto x).comp hx).sub (hn.smul hy))
  have h₂ := weak_of_strong (((D.Q.continuous.tendsto y).comp hy).add (hn.smul hx))
  exact ⟨Dirichlet.weak_limit hg (fun n => (h n).1) (weak_of_strong hx)
    (h₁.sub (hv.map (inject hg).toContinuousLinearMap)),
    Dirichlet.weak_limit hg (fun n => (h n).2) (weak_of_strong hy)
    (h₂.sub (hw.map (inject hg).toContinuousLinearMap))⟩

theorem harmonicCost_limit (D : Linearized P a p) (hv : WeakLimit V u) (hw : WeakLimit W v)
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) (hn : Tendsto N atTop (𝓝 0))
    (he : ∀ n, harmonicCost D (V n) (W n) (X n) (Y n) ≤ N n) :
    harmonicCost D u v x y ≤ 0 := by
  have h₁ := ((hv u).const_mul 2).sub_const (‖u‖^2)
  have h₂ := ((hw v).const_mul 2).sub_const (‖v‖^2)
  have h₃ := (hx.inner (𝕜 := ℝ) ((D.M.continuous.tendsto x).comp hx)).add
    (hy.inner ((D.M.continuous.tendsto y).comp hy))
  have hh := (h₁.add h₂).add h₃
  simp only [real_inner_self_eq_norm_sq,two_mul,add_sub_cancel_right] at hh
  refine le_of_tendsto_of_tendsto hh hn (Eventually.of_forall fun n => ?_)
  have hi := sq_nonneg ‖V n-u‖
  have hj := sq_nonneg ‖W n-v‖
  rw [norm_sub_sq_real] at hi hj
  apply le_trans _ (he n)
  simp only [harmonicCost,Function.comp_apply]
  linarith only [hi,hj]

open Interpolation

theorem failed_direction (ht : Triple P a u p) (hp : Model P) (D : Linearized P a p)
    (h : ¬StrictFrequency P a) :
    ∃ (ν : ℝ) (u v : U g) (x y : H g), Harmonic D ν (inject hp.geometry u)
      (inject hp.geometry v) x y ∧ x ≠ 0 ∧ harmonicCost D u v x y ≤ 0 := by
  rw [ht.freq_iff D hp] at h
  push Not at h
  let C := 2*‖D.M‖
  choose N V W X Y hH he hb hc using fun n => normalize_fail
    (h (mesh n/2) (half_pos (mesh_pos n))) (div_le_div_of_nonneg_right (mesh_le n) zero_le_two)
  obtain ⟨K,hK,hk⟩ := Harmonic.freq_compact (C := C) hp.geometry D (by unfold C;positivity)
  obtain ⟨⟨ν,x,y⟩,_,σ,hσ,hl⟩ := hK.tendsto_subseq (x := fun n => (N n,X n,Y n))
    (fun n => hk (hH n) (he n) (hb n))
  obtain ⟨b,τ,hτ,hv⟩ := weak_subseq (u := V ∘ σ) (R := Real.sqrt C)
    (fun n => Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg ‖W (σ n)‖)).trans (hb _)))
  obtain ⟨c,ι,hι,hw⟩ := weak_subseq (u := W ∘ σ ∘ τ) (R := Real.sqrt C)
    (fun n => Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg ‖V (σ (τ n))‖)).trans (hb _)))
  let i := σ ∘ τ ∘ ι
  have hi := (hσ.comp (hτ.comp hι)).tendsto_atTop
  have hj := (hτ.comp hι).tendsto_atTop
  have hx : Tendsto (X ∘ i) atTop (𝓝 x) := hl.snd_nhds.fst_nhds.comp hj
  have hy : Tendsto (Y ∘ i) atTop (𝓝 y) := hl.snd_nhds.snd_nhds.comp hj
  have hh := Harmonic.weak hp.geometry (D := D) (N := N ∘ i)
    (fun n => hH (i n)) (hl.fst_nhds.comp hj) (hv.subseq hι) hw hx hy
  have hm : Tendsto (fun n => mesh (i n)/2*C) atTop (𝓝 0) := by
    simpa only [zero_div,zero_mul,Function.comp_apply,i] using! ((mesh_tendsto.comp hi).div_const 2).mul_const C
  have hq := harmonicCost_limit D (hv.subseq hι) hw hx hy hm (fun n => (hc (i n)).trans
    (mul_le_mul_of_nonneg_left (hb _) (half_pos (mesh_pos _)).le))
  by_cases hu : x = 0
  · have hn : ‖x‖^2+‖y‖^2 = 1 := tendsto_nhds_unique
      ((hx.norm.pow 2).add (hy.norm.pow 2)) (tendsto_const_nhds.congr fun n => (he (i n)).symm)
    refine ⟨ν,c,-b,y,-x,hh.rotate,fun h' => by simp [hu,h'] at hn,?_⟩
    simpa only [harmonicCost,norm_neg,map_neg,inner_neg_left,inner_neg_right,neg_neg,
      add_comm (‖c‖^2),add_comm ⟪y,D.M y⟫_ℝ] using hq
  exact ⟨ν,b,c,x,y,hh,hu,hq⟩

end HeatSelection
