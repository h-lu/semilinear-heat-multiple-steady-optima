module

public import HeatProof.RepeatPeak

/-!
# Compactness with square-integrable heat sources
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {T t R M : ℝ} {x : H g} {w y : Path g}
    {X : ℕ → H g} {W Y Z : ℕ → Path g} {d : ℕ → ℝ}

namespace LinearHeat

theorem compact_at (hg : Allowed g) (hy : ∀ n, LinearHeat T (X n) (W n) (Y n))
    (hx : ∀ n, ‖X n‖ ≤ R) (hw : ∀ n, (∫ r, ‖W n r‖^2 ∂dt 0 T) ≤ M)
    (ht : 0 < t) (ht' : t ≤ T) :
    ∃ z : H g, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => Y (σ n) t) atTop (𝓝 z) := by
  have hh (n) := (hy n).smooth hg (hx n) (M := M/2)
    (by rw [mul_div_cancel₀ _ two_ne_zero];exact hw n) ht ht'
  obtain ⟨a,_,σ,hσ,ha⟩ := (gradientBall_compact hg _).tendsto_subseq
    (x := fun n => Y n t) hh
  exact ⟨a,σ,hσ,ha⟩

theorem compact_subseq (hg : Allowed g) (hy : ∀ n, LinearHeat T (X n) (W n) (Y n))
    (hx : Tendsto X atTop (𝓝 x)) (hw : ∀ n, (∫ r, ‖W n r‖^2 ∂dt 0 T) ≤ M) :
    ∃ (z : Path g) (σ : ℕ → ℕ), StrictMono σ ∧ ContinuousOn z (Icc 0 T) ∧
      TendstoUniformlyOn (Y ∘ σ) z atTop (Icc 0 T) := by
  let V n := (hy n).forcing.toLp _
  have hb (n) : ‖V n‖ ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    unfold V
    rw [norm_sq_toLp]
    exact hw n
  obtain ⟨f,σ,hσ,hf⟩ := HeatSelection.weak_subseq hb
  obtain ⟨z,hz,τ,hτ,hl⟩ := weak_subseq
    (X := X ∘ σ) (Y := Y ∘ σ) (W := W ∘ σ) (B := V ∘ σ) hg
    (fun _ => hy _) (hx.comp hσ.tendsto_atTop) (Lp.memLp f)
    (fun n => (hy (σ n)).forcing.coeFn_toLp) (by rwa [Lp.toLp_coeFn])
  exact ⟨_,_,hσ.comp hτ,hz.continuous,hl⟩

theorem closed (hg : Allowed g) (ht : 0 ≤ T)
    (hy : ∀ n, LinearHeat T (Y n 0) (W n) (Y n))
    (hw : MemLp w 2 (dt 0 T))
    (hf : Tendsto (fun n => (hy n).forcing.toLp _) atTop (𝓝 (hw.toLp _)))
    (hl : TendstoUniformlyOn Y y atTop (Icc 0 T)) :
    LinearHeat T (y 0) w y := by
  obtain ⟨z,hz,σ,hσ,hu⟩ := weak_subseq hg hy (hl.tendsto_at ⟨le_rfl,ht⟩) hw
    (fun n => (hy n).forcing.coeFn_toLp) (weak_of_strong hf)
  have he : EqOn z y (Icc 0 T) := fun r hr =>
    tendsto_nhds_unique (hu.tendsto_at hr) ((hl.tendsto_at hr).comp hσ.tendsto_atTop)
  refine ⟨ht,hw,hz.continuous.congr he.symm,rfl,?_⟩
  intro s hs hst
  obtain ⟨v,h,hd,ha⟩ := hz.strong s hs hst
  have he' := he.mono (Icc_subset_Icc_left hs.le)
  refine ⟨v,h,⟨hd.1,hd.2.1,fun r hr => ?_,?_⟩,ha⟩
  · rw [← he' hr,← he' (left_mem_Icc.mpr hst.le)]
    exact hd.2.2.1 r hr
  filter_upwards [dt_ae s T,hd.2.2.2] with r hr hh
  rwa [← he' (Ioo_subset_Icc_self hr)]

end LinearHeat
end HeatSelection
