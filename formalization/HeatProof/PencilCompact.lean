module

public import HeatProof.HarmonicCompact

/-!
# Compactness of normalized approximate kernels on a vertical line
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

theorem coupling_bound (hg : Allowed g) (D : Linearized P a p) (σ : ℝ) :
    ∃ L : ℝ, ∀ X : Modes g, ‖X‖ ≤ 1 → ‖coupling hg D σ X‖ ≤ L := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    ((coupling_cont hg D σ).continuousAt (x := 0)) 1 one_pos
  refine ⟨1/(δ/2),fun X hx => (le_div_iff₀' (half_pos hδ)).mpr ?_⟩
  have hb : dist ((δ/2) • X) 0 < δ := by
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (half_pos hδ).le]
    exact (mul_le_of_le_one_right (half_pos hδ).le hx).trans_lt (half_lt_self hδ)
  have he : coupling hg D σ 0 = 0 := by simp [coupling]
  simpa only [he,dist_zero_right,coupling_smul,norm_smul,Real.norm_of_nonneg (half_pos hδ).le]
    using (h hb).le

theorem pencil_compact (hg : Allowed g) (D : Linearized P a p) (σ : ℝ) :
    ∃ K : Set (ℝ × Modes g), IsCompact K ∧ ∀ (ν : ℝ) (F X : Modes g),
      Pencil hg D σ ν F X → ‖X‖ = 1 → ‖F‖ ≤ 1 → (ν,X) ∈ K := by
  obtain ⟨L,hL⟩ := coupling_bound hg D σ
  let B := 1+L
  have hc := poisson_image_compact hg (‖D.Q‖ * 1 + 3*B)
  refine ⟨_,(isCompact_Icc (a := -(2*B)) (b := 2*B)).prod
    ((hc.prod hc).prod (hc.prod hc)),fun ν F X h hx hf => ?_⟩
  have h₀ : ‖F - coupling hg D σ X‖ ≤ B :=
    (norm_sub_le _ _).trans (add_le_add hf (hL X hx.le))
  have hn := diagonal.large h h₀
  rw [hx,mul_one] at hn
  have hz := hx.le
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def] at hz h₀
  simp only [max_le_iff] at hz h₀
  exact ⟨abs_le.mp hn,h.1.compact hg h₀.1.1 h₀.1.2 hz.1.1 hz.1.2,
    h.2.compact hg h₀.2.1 h₀.2.2 hz.2.1 hz.2.2⟩

theorem pencil_limit {N : ℕ → ℝ} {F X : ℕ → Modes g} {f x : Modes g}
    (h : ∀ n, Pencil hg D σ (N n) (F n) (X n))
    (hn : Tendsto N atTop (𝓝 ν)) (hf : Tendsto F atTop (𝓝 f)) (hx : Tendsto X atTop (𝓝 x)) :
    Pencil hg D σ ν f x := by
  have hh := hf.sub (((coupling_cont hg D σ).tendsto x).comp hx)
  have h₁ := hx.fst_nhds
  have h₂ := hx.snd_nhds
  exact ⟨Harmonic.tendsto hg (fun n => (h n).1) hn hh.fst_nhds.fst_nhds
      hh.fst_nhds.snd_nhds h₁.fst_nhds h₁.snd_nhds,
    Harmonic.tendsto hg (fun n => (h n).2) hn.neg hh.snd_nhds.fst_nhds
      hh.snd_nhds.snd_nhds h₂.fst_nhds h₂.snd_nhds⟩

end HeatSelection
