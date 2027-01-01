module

public import HeatProof.Barrier

/-!
# Maximum principle with an L² initial trace and zero boundary values
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {s T k : ℝ} {y v h : Path g}

theorem Primitive.barrier_deriv (hy : Primitive s T y v) (ht : s ≤ T)
    (hg : Allowed g) (hk : 0 ≤ k) :
    (∫ r, ⟪Barrier.test hk (y r),v r⟫_ℝ ∂dt s T) =
      Barrier.energy k (y T) - Barrier.energy k (y s) := by
  have hc := (Barrier.energy_lip hg hk).comp_absolutelyContinuousOnInterval (hy.ac ht)
  have he : (fun r => ⟪Barrier.test hk (y r),v r⟫_ℝ) =ᵐ[dt s T]
      deriv (Barrier.energy k ∘ y) := by
    filter_upwards [hy.hasDeriv ht,ae_restrict_of_ae hc.ae_differentiableAt,dt_ae_closed s T]
      with r hr hd hm
    have hd' := (hd (mem_uIcc_of_le hm.1 hm.2)).hasDerivAt
    let f := Barrier.test hk (y r)
    have hmin : IsLocalMin (fun t => (Barrier.energy k ∘ y) t - ⟪f,y t⟫_ℝ) r := by
      refine Eventually.of_forall fun t => ?_
      have h := Barrier.support hg hk (y r) (y t)
      rw [inner_sub_right] at h
      simp only [Function.comp_apply,f]
      linarith only [h]
    have h := hmin.hasDerivAt_eq_zero (hd'.sub (HasDerivAt.inner ℝ (hasDerivAt_const r f) hr))
    symm
    simpa only [inner_zero_left,add_zero,sub_eq_zero] using
      (show deriv (Barrier.energy k ∘ y) r - (⟪f,v r⟫_ℝ + ⟪(0:H g),y r⟫_ℝ) = 0 from h)
  rw [integral_congr_ae he,dt_integral ht]
  exact hc.integral_deriv_eq_sub

theorem Barrier.nonpos (hk : 0 ≤ k) {x h v : H g} (hd : Dirichlet x h)
    (hle : ∀ᵐ ξ ∂dx g, k < x ξ → v ξ ≤ h ξ) : ⟪test hk x,v⟫_ℝ ≤ 0 := by
  apply le_trans _ (hd.comp_nonpos (smooth k) (zero hk) (mono k) (lip k).choose_spec)
  change ⟪test hk x,v⟫_ℝ ≤ ⟪test hk x,h⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  filter_upwards [test_ae hk x,hle] with ξ he hξ
  rw [Real.inner_apply,Real.inner_apply,he]
  rcases le_or_gt (x ξ) k with h|h
  · rw [show (problem g k).f (x ξ) = 0 from Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
    simp
  exact mul_le_mul_of_nonneg_left (hξ h) (Real.smoothTransition.nonneg _)

theorem Derivatives.upper (hy : Derivatives s T y v h) (ht : s ≤ T)
    (hg : Allowed g) (hk : 0 ≤ k)
    (hle : ∀ᵐ r ∂dt s T, ∀ᵐ ξ ∂dx g, k < y r ξ → v r ξ ≤ h r ξ) :
    Barrier.energy k (y T) ≤ Barrier.energy k (y s) := by
  rw [← sub_nonpos,← hy.primitive.barrier_deriv ht hg hk]
  apply integral_nonpos_of_ae
  filter_upwards [hy.2.2.2,hle] with _ hd hl using Barrier.nonpos hk hd hl

theorem heat_upper (hg : Allowed g) (hk : 0 ≤ k) (ht : 0 ≤ T)
    (hc : ContinuousOn y (Icc 0 T)) (h₀ : ∀ᵐ ξ ∂dx g, y 0 ξ ≤ k)
    (hy : ∀ s : ℝ, 0 < s → s < T → ∃ v h : Path g, Derivatives s T y v h ∧
      ∀ᵐ r ∂dt s T, ∀ᵐ ξ ∂dx g, k < y r ξ → v r ξ ≤ h r ξ) :
    ∀ᵐ ξ ∂dx g, y T ξ ≤ k := by
  have h := closed_trace_bound ((Barrier.energy_lip hg hk).continuous.comp_continuousOn hc)
    (integrable_const (0:ℝ)) ht (fun s hs hst => by
      obtain ⟨v,w,hv,hl⟩ := hy s hs hst
      rw [integral_zero]
      exact sub_nonpos.mpr (hv.upper hst.le hg hk hl))
  simp only [Function.comp_apply,integral_zero,(Barrier.energy_zero hg hk _).mpr h₀,sub_zero] at h
  exact (Barrier.energy_zero hg hk _).mp (h.antisymm (Barrier.energy_nonneg hg hk _))

theorem Derivatives.sub {z w F : Path g} (hy : Derivatives s T y v h)
    (hz : Derivatives s T z w F) : Derivatives s T (y-z) (v-w) (h-F) :=
  ⟨hy.1.sub hz.1,hy.2.1.sub hz.2.1,(hy.primitive.sub hz.primitive).2,by
    filter_upwards [hy.2.2.2,hz.2.2.2] with _ h₁ h₂ using h₁.sub h₂⟩

theorem Derivatives.neg (hy : Derivatives s T y v h) : Derivatives s T (-y) (-v) (-h) := by
  refine ⟨hy.1.neg,hy.2.1.neg,fun r hr => ?_,?_⟩
  · simp only [Pi.neg_apply,integral_neg,hy.2.2.1 r hr];abel
  filter_upwards [hy.2.2.2] with r hd
  simpa only [neg_one_smul,Pi.neg_apply] using hd.smul (-1)

end HeatSelection
