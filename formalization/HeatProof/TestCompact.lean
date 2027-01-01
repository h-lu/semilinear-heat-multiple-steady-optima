module

public import HeatProof.Averages

/-!
# Compactness for interior test sequences by weak convergence and averaging
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


theorem Test.sub {φ ψ : Space g → ℝ} {O : Set (Space g)}
    (hφ : Test O φ) (hψ : Test O ψ) : Test O (φ-ψ) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hφ.add (hψ.smul (-1))

theorem firstPair_sub {φ ψ : Space g → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    firstPair (φ-ψ) (hφ.sub hψ) = firstPair φ hφ - firstPair ψ hψ := by
  apply Prod.ext
  · exact field_sub hφ.continuous hψ.continuous
  · funext i
    simp only [firstPair,Prod.snd_sub,Pi.sub_apply]
    rw [← field_sub]
    congr 1
    exact partial_sub hφ hψ

variable {φ : ℕ → Space g → ℝ} {R C : ℝ} {a : H g}

theorem average_cauchy (h : ∀ k, Test (domain g) (φ k))
    (hb : ∀ k, ‖field (φ k) (h k).1.continuous‖ ≤ R)
    (ha : WeakLimit (fun k => field (φ k) (h k).1.continuous) a) (δ : ℝ) :
    Tendsto (fun p : ℕ × ℕ => ‖field (localSum δ (φ p.1 - φ p.2))
      (((h p.1).sub (h p.2)).localSum_continuous δ)‖) atTop (𝓝 0) := by
  let u k := field (φ k) (h k).1.continuous
  let f := fun p : ℕ × ℕ => localSum δ (φ p.1 - φ p.2)
  have hf (p : ℕ × ℕ) : Continuous (f p) := ((h p.1).sub (h p.2)).localSum_continuous _
  have he (p : ℕ × ℕ) (x : Space g) :
      f p x = ⟪u p.1,ballWeight x δ⟫_ℝ - ⟪u p.2,ballWeight x δ⟫_ℝ := by
    unfold f u
    rw [((h p.1).sub (h p.2)).localSum_inner,
      field_sub (h p.1).1.continuous (h p.2).1.continuous,inner_sub_left]
  let M := ‖field (fun _ : Space g => (1:ℝ)) continuous_const‖
  have hb' (k : ℕ) (x : Space g) : |⟪u k,ballWeight x δ⟫_ℝ| ≤ R * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb k) (ballWeight_norm x δ)
      (norm_nonneg _) ((norm_nonneg _).trans (hb k)))
  have hl : Tendsto (fun p => ∫ x, (f p x) ^ 2 ∂dx g) atTop (𝓝 0) := by
    rw [← integral_zero (μ := dx g) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (R*M+R*M)^2)
      (Eventually.of_forall fun p => ((hf p).pow 2).aestronglyMeasurable) ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun p => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),← sq_abs, he]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (hb' _ _) (hb' _ _))) _
    · refine Eventually.of_forall fun x => ?_
      have hl := cauchySeq_iff_tendsto_dist_atTop_0.mp (ha (ballWeight x δ)).cauchySeq
      simpa only [Real.dist_eq,sq_abs,he,u,zero_pow (by decide : (2:ℕ) ≠ 0)] using hl.pow 2
  have he' (p : ℕ × ℕ) :
      ∫ x, (f p x) ^ 2 ∂dx g = ‖field (f p) (hf p)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,field_inner_field]
    simp only [sq]
  simpa only [he',Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hl.sqrt

theorem test_cauchy (h : ∀ k, Test (domain g) (φ k))
    (hb : ∀ k, ‖field (φ k) (h k).1.continuous‖ ≤ R)
    (hc : ∀ k, gradSize (firstPair (φ k) (h k).1).2 ≤ C)
    (ha : WeakLimit (fun k => field (φ k) (h k).1.continuous) a) :
    CauchySeq (fun k => field (φ k) (h k).1.continuous) := by
  have hC := (gradSize_nonneg _).trans (hc 0)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε / 2 / (C+C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (C+C+1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  have hl := (average_cauchy h hb ha δ).div_const ((shifts g δ).real univ)
  rw [zero_div] at hl
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self.mp (hl.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm,← field_sub]
  apply lt_of_le_of_lt (((h m).sub (h n)).average_error hδ)
  rw [firstPair_sub (h m).1 (h n).1,Prod.snd_sub]
  have hgrad := (gradSize_sub _ _).trans (add_le_add (hc m) (hc n))
  apply add_lt_of_lt_sub_right
  apply (hN m n hm hn).trans_le
  linarith only [he,hδ,mul_le_mul_of_nonneg_left hgrad hδ.le]

end HeatSelection
