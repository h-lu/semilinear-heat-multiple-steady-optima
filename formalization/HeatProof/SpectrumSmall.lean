module

public import HeatProof.GlobalNecessary
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Finiteness of the spectral obstructions away from zero
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E}

theorem span_separate (V : Submodule ℂ E) (hc : IsClosed (V : Set E))
    {x : E} (hx : x ∉ V) :
    ∃ y : E, ‖y‖ = 1 ∧ (∀ z ∈ V, 1/2 ≤ ‖y-z‖) ∧
      ∃ (c : ℝ) (w : E), w ∈ V ∧ y = (c : ℂ) • (x-w) := by
  have hv : (V : Set E).Nonempty := ⟨0,V.zero_mem⟩
  have hd := (hc.notMem_iff_infDist_pos hv).mp hx
  obtain ⟨w,hw,hw'⟩ := (Metric.infDist_lt_iff (x := x) hv).mp (lt_add_of_pos_right _ hd)
  have hb := (Metric.infDist_le_dist_of_mem (x := x) hw)
  rw [dist_eq_norm] at hw' hb
  have hn := hd.trans_le hb
  refine ⟨(↑(‖x-w‖⁻¹) : ℂ) • (x-w),?_,fun z hz => ?_,_,w,hw,rfl⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
  have hi := Metric.infDist_le_dist_of_mem (x := x)
    (show w + (‖x-w‖ : ℂ) • z ∈ (V : Set E) from V.add_mem hw (V.smul_mem _ hz))
  rw [dist_eq_norm,← sub_sub] at hi
  rw [show (↑(‖x-w‖⁻¹) : ℂ) • (x-w) - z =
      (↑(‖x-w‖⁻¹) : ℂ) • ((x-w) - (‖x-w‖ : ℂ) • z) by
        rw [Complex.ofReal_inv]; conv_rhs => rw [smul_sub,inv_smul_smul₀ (by exact_mod_cast hn.ne')],
    norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hn).le,le_inv_mul_iff₀ hn]
  linarith only [hw',hi]

theorem spectrum_finite (h : IsCompactOperator T) {r : ℝ} (hr : 0 < r) :
    {z : ℂ | r ≤ ‖z‖ ∧ Module.End.HasEigenvalue T.toLinearMap z}.Finite := by
  by_contra hi
  let e := Set.Infinite.natEmbedding _ hi
  let ev (n : ℕ) : ℂ := e n
  have hi' : Function.Injective ev := Subtype.val_injective.comp e.injective
  have hb (n : ℕ) : r ≤ ‖ev n‖ := (e n).property.1
  choose x hx using fun n : ℕ => (e n).property.2.exists_hasEigenvector
  have hi'' := Module.End.eigenvectors_linearIndependent' T.toLinearMap ev hi' x hx
  let V n := Submodule.span ℂ (x '' Iio n)
  have hp n : IsClosed (V n : Set E) := by
    have : FiniteDimensional ℂ (V n) := FiniteDimensional.span_of_finite ℂ
      ((finite_Iio n).image x)
    exact (V n).isClosed_of_finiteDimensional
  have hm n {w : E} (hw : w ∈ V n) : T w ∈ V n := by
    refine Submodule.span_induction (p := fun v _ => T v ∈ V n) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i,hi,rfl⟩
      rw [show T (x i) = ev i • x i from (hx i).apply_eq_smul]
      exact (V n).smul_mem _ (Submodule.subset_span (mem_image_of_mem x hi))
    · rw [map_zero];exact (V n).zero_mem
    · intro _ _ _ _ ha hb
      rw [map_add];exact (V n).add_mem ha hb
    · intro a v _ ha
      rw [map_smul];exact (V n).smul_mem _ ha
  choose y hy hz c w hw he using fun n => span_separate (V n) (hp n)
    (hi''.notMem_span_image (show n ∉ Iio n from lt_irrefl n))
  have hsep (i n) (hin : i < n) : r/2 ≤ dist (T (y n)) (T (y i)) := by
    have h₁ : T (y i) ∈ V n := by
      rw [he i]
      exact hm n ((V n).smul_mem _ ((V n).sub_mem (Submodule.subset_span
        (mem_image_of_mem x hin)) (Submodule.span_mono (image_mono (Iio_subset_Iio hin.le)) (hw i))))
    have h₂ : ev n • y n - T (y n) ∈ V n := by
      rw [he n,map_smul,map_sub,show T (x n) = ev n • x n from (hx n).apply_eq_smul,
        smul_comm (ev n),← smul_sub,smul_sub (ev n),sub_sub_sub_cancel_left]
      exact (V n).smul_mem _ ((V n).sub_mem (hm n (hw n)) ((V n).smul_mem _ (hw n)))
    have hn := (hr.trans_le (hb n)).ne'
    have hh := hz n _ ((V n).smul_mem (ev n)⁻¹ ((V n).add_mem h₂ h₁))
    have hh' := mul_le_mul (hb n) hh (by norm_num) (norm_nonneg _)
    rw [← norm_smul,smul_sub,smul_inv_smul₀ (norm_ne_zero_iff.mp hn)] at hh'
    rw [dist_eq_norm]
    simpa only [sub_add_eq_sub_sub,sub_sub_cancel,div_eq_mul_inv,one_mul] using hh'
  obtain ⟨K,hK,hk⟩ := h.image_closedBall_subset_compact 1
  obtain ⟨a,_,σ,hσ,hl⟩ := hK.tendsto_subseq (x := fun n => T (y n))
    (fun n => hk ⟨_,mem_closedBall_zero_iff.mpr (hy n).le,rfl⟩)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl (r/4) (by positivity))
  have h₃ := (hsep _ _ (hσ (Nat.lt_succ_self n))).trans (dist_triangle_right _ _ a)
  simp only [Function.comp_apply] at hn
  linarith only [h₃,hn _ (le_refl n),hn _ (Nat.le_succ n)]

end HeatSelection
