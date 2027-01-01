module

public import HeatProof.DiagonalClosing

/-!
# Sequential compactness over an entire period, including the identified ends
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}


theorem linear_closed_compact {w y : ℕ → Path g} {R : ℝ}
    (hg : Allowed g) (ht : 0 < t) (hr : 0 ≤ R)
    (hy : ∀ n, LinearHeat t (y n 0) (w n) (y n))
    (he : ∀ n, y n t = y n 0) (hw : ∀ n, ∀ r ∈ Icc 0 t, ‖w n r‖ ≤ R) :
    ∃ z : Path g, ContinuousOn z (Icc 0 t) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (y ∘ σ) z atTop (Icc 0 t) := by
  have hn n := linear_bound hg ht (hy n) (he n) hr (hw n) 0 (left_mem_Icc.mpr ht.le)
  have hh n := uniform_sq_bound (hy n).forcing ht.le ((dt_ae_closed _ _).mono (hw n))
  obtain ⟨x,σ,hσ,hx⟩ := LinearHeat.compact_at hg hy hn hh ht le_rfl
  simp only [he] at hx
  obtain ⟨z,τ,hτ,hz,hl⟩ := LinearHeat.compact_subseq hg (Y := y ∘ σ)
    (W := w ∘ σ) (fun n => hy (σ n)) hx (fun n => hh _)
  exact ⟨_,hz,σ ∘ τ,hσ.comp hτ,hl⟩

theorem diagonal_compact {Z F : ℕ → ℝ → E g} {R : ℝ}
    (hg : Allowed g) (ht : 0 < t) (hr : 0 ≤ R)
    (hz : ∀ n, ClosedArc 0 t (Z n) (F n))
    (hf : ∀ n, ∀ r ∈ Icc 0 t, ‖F n r‖ ≤ R) :
    ∃ z : ℝ → E g, ContinuousOn z (Icc 0 t) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (Z ∘ σ) z atTop (Icc 0 t) := by
  have he n := (hz n).2
  obtain ⟨y,hy,σ,hσ,hl⟩ := linear_closed_compact hg ht hr
    (fun n => ((hz n).components hg ht).1) (by intro n; simp only [firstPart,he])
    (fun n r h => (norm_fst_le _).trans (hf n r h))
  obtain ⟨p,hp,τ,hτ,hm⟩ := linear_closed_compact hg ht hr
    (fun n => ((hz (σ n)).components hg ht).2)
    (by intro n; simp only [backwards_start,backwards_end,lastPart,he]) (by
      intro n r h
      rw [Pi.neg_apply,norm_neg]
      exact (norm_snd_le _).trans (hf _ _ ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩))
  refine ⟨fun r => (y r,backwards t p r),hy.prodMk (backwards_cont hp),σ ∘ τ,hσ.comp hτ,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hτ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hl ε hε),
    Metric.tendstoUniformlyOn_iff.mp hm ε hε] with n hn hk r hu
  rw [Prod.dist_eq]
  apply max_lt (hn r hu)
  simpa only [backwards,sub_sub_cancel,lastPart,Function.comp_apply] using!
    hk (t-r) ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩

end Spectral
end HeatSelection.Switch
