module

public import HeatProof.Shift

/-!
# Testing second derivatives with a smooth monotone composition

Only interior tests are composed. The limit uses convergence in the
reviewed zero-trace norm and does not require pointwise derivative traces.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ : Space g → ℝ} {ψ : ℝ → ℝ} {K : NNReal}
    {u h : H g} {G : Gradient g} {i : Fin g.n}

theorem Test.comp (hφ : Test (domain g) φ) (hs : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) :
    Test (domain g) (ψ ∘ φ) :=
  ⟨hs.comp hφ.1,hφ.2.1.comp_left hz,(tsupport_comp_subset hz _).trans hφ.2.2⟩

theorem comp_field (hφ : Continuous φ) (hl : LipschitzWith K ψ) (hz : ψ 0 = 0) :
    hl.compLp hz (field φ hφ) = field (ψ ∘ φ) (hl.continuous.comp hφ) := by
  apply Lp.ext
  exact (hl.coeFn_compLp hz _).trans (((field_ae (hf := hφ)).fun_comp ψ).trans field_ae.symm)

theorem comp_gradient_le (hφ : ContDiff ℝ ∞ φ) (hs : ContDiff ℝ ∞ ψ)
    (hl : LipschitzWith K ψ) (i : Fin g.n) :
    ‖(firstPair (ψ ∘ φ) (hs.comp hφ)).2 i‖ ≤ K * ‖(firstPair φ hφ).2 i‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [field_ae (hf := (smooth_partial (hs.comp hφ) i).continuous),
    field_ae (hf := (smooth_partial hφ i).continuous)] with x h1 h2
  simp only [firstPair,h1,h2,partial_chain hφ (hs.differentiable (by simp)),norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz hl) (norm_nonneg _)

theorem comp_gradient_nonneg (hφ : ContDiff ℝ ∞ φ) (hs : ContDiff ℝ ∞ ψ)
    (hm : Monotone ψ) (i : Fin g.n) :
    0 ≤ ⟪(firstPair (ψ ∘ φ) (hs.comp hφ)).2 i,(firstPair φ hφ).2 i⟫_ℝ := by
  simp only [firstPair,field_inner_field]
  apply integral_nonneg
  intro x
  dsimp only [Pi.zero_apply]
  rw [partial_chain hφ (hs.differentiable (by simp)),mul_assoc]
  exact mul_nonneg hm.deriv_nonneg (mul_self_nonneg _)

theorem comp_test_bound (hφ : Test (domain g) φ) (hd : WeakD i u h)
    (hs : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) (hm : Monotone ψ) (hl : LipschitzWith K ψ) :
    ⟪hl.compLp hz (field φ hφ.1.continuous),h⟫_ℝ ≤
      K * ‖(firstPair φ hφ.1).2 i‖ * ‖(firstPair φ hφ.1).2 i-u‖ := by
  rw [comp_field,weakD_iff.mp hd _ (hφ.comp hs hz)]
  let a := (firstPair (ψ ∘ φ) (hs.comp hφ.1)).2 i
  let b := (firstPair φ hφ.1).2 i
  change -⟪a,u⟫_ℝ ≤ K * ‖b‖ * ‖b-u‖
  calc
    _ ≤ ⟪a,b-u⟫_ℝ := by
      rw [inner_sub_right]
      exact neg_le_sub_iff_le_add.mpr (by
        have he : 0 ≤ ⟪a,b⟫_ℝ := comp_gradient_nonneg hφ.1 hs hm i
        linarith only [he])
    _ ≤ ‖a‖ * ‖b-u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (comp_gradient_le hφ.1 hs hl i) (norm_nonneg _)

theorem ZeroTrace.comp_second_nonpos (hu : ZeroTrace u G) (hd : WeakD i (G i) h)
    (hs : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) (hm : Monotone ψ) (hl : LipschitzWith K ψ) :
    ⟪hl.compLp hz u,h⟫_ℝ ≤ 0 := by
  obtain ⟨_,φ,hφ,h1,h2⟩ := hu
  have hv := (field_limit fun k => (hφ k).1.continuous).mpr h1
  have hw := (field_limit fun k => (smooth_partial (hφ k).1 i).continuous).mpr (h2 i)
  have hf := ((hl.continuous_compLp hz).continuousAt.tendsto.comp hv).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := h))
  have he := ((tendsto_const_nhds (x := (K:ℝ))).mul hw.norm).mul
    ((hw.sub (tendsto_const_nhds (x := G i))).norm)
  simpa only [sub_self,norm_zero,mul_zero] using le_of_tendsto_of_tendsto' hf he
    (fun k => comp_test_bound (hφ k) hd hs hz hm hl)

theorem Dirichlet.comp_nonpos (hu : Dirichlet u h)
    (hs : ContDiff ℝ ∞ ψ) (hz : ψ 0 = 0) (hm : Monotone ψ) (hl : LipschitzWith K ψ) :
    ⟪hl.compLp hz u,h⟫_ℝ ≤ 0 := by
  obtain ⟨G,D,hG,hD,rfl⟩ := hu
  rw [inner_sum]
  exact Finset.sum_nonpos fun i _ => hG.comp_second_nonpos (hD i i) hs hz hm hl

end HeatSelection
