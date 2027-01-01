module

public import HeatProof.Reverse

/-!
# Duality on a closed interval with rough traces at opposite ends
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

theorem trace_identity {f w : ℝ → ℝ} (ht : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hw : Integrable w (dt 0 T))
    (h : ∀ a b : ℝ, 0 < a → a < b → b < T → f b - f a = ∫ r, w r ∂dt a b) :
    f T - f 0 = ∫ r, w r ∂dt 0 T := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [dt_same]
  let F (r : ℝ) := f r - ∫ t, w t ∂dt 0 r
  have hc : ContinuousOn F (Icc 0 T) := hf.sub (integral_from_left_continuous hw ht.le)
  have he : EqOn F (fun _ => F (T/2)) (Ioo 0 T) := by
    have hi {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a < b) : F a = F b := by
      have hj := dt_integral_add ha.le hab.le (hw.mono_measure (dt_mono le_rfl hb.le))
      unfold F
      linarith only [hj,h a b ha hab hb]
    intro t h₁
    rcases lt_trichotomy t (T/2) with hl|hl|hl
    · exact hi h₁.1 (half_lt_self ht) hl
    · rw [hl]
    exact (hi (half_pos ht) h₁.2 hl).symm
  have he' : EqOn F (fun _ => F (T/2)) (Icc 0 T) := by
    rw [← closure_Ioo ht.ne] at hc ⊢
    exact he.of_subset_closure hc continuousOn_const subset_closure Subset.rfl
  have h₀ := (he' (left_mem_Icc.mpr ht.le)).trans (he' (right_mem_Icc.mpr ht.le)).symm
  simp only [F,dt_same,integral_zero_measure,sub_zero] at h₀
  linarith only [h₀]

namespace LinearHeat

theorem interior (hy : LinearHeat T x W y) (ha : 0 < a) (hab : a < b) (hb : b ≤ T) :
    ∃ v h : Path g, Derivatives a b y v h ∧ ∀ᵐ r ∂dt a b, v r = h r + W r :=
  (hy.restrict (ha.trans hab).le hb).strong _ ha hab

theorem backward (hy : LinearHeat T x W y) (ha : 0 ≤ a) (hab : a < b) (hb : b < T) :
    ∃ v h : Path g, Derivatives a b (backwards T y) v h ∧
      ∀ᵐ r ∂dt a b, v r = -(h r + W (T-r)) := by
  obtain ⟨v,h,hd,he⟩ := hy.interior (sub_pos.mpr hb) (sub_lt_sub_left hab T) (sub_le_self _ ha)
  refine ⟨_,_,hd.reverse,?_⟩
  filter_upwards [(backwards_dt T a b).quasiMeasurePreserving.ae he] with r hr
  simp only [Pi.neg_apply,backwards,hr]

theorem pairing (hy : LinearHeat T x W y) (hz : LinearHeat T c F z) :
    ⟪y T,c⟫_ℝ - ⟪x,z T⟫_ℝ = ∫ r, ⟪W r,z (T-r)⟫_ℝ - ⟪y r,F (T-r)⟫_ℝ ∂dt 0 T := by
  have h := trace_identity hy.nonneg (hy.continuous.inner (𝕜 := ℝ) (backwards_cont hz.continuous))
    ((dt_inner_integrable hy.forcing (dt_memLp (backwards_cont hz.continuous) _)).sub
    (dt_inner_integrable (dt_memLp hy.continuous _) (hz.forcing.comp_measurePreserving
      (backwards_whole T)))) (by
        intro a b ha hab hb
        obtain ⟨v,h,hd,he⟩ := hy.interior ha hab hb.le
        obtain ⟨p,l,hp,hq⟩ := hz.backward ha.le hab hb
        rw [← hd.primitive.inner_integral hp.primitive hab.le]
        apply integral_congr_ae
        filter_upwards [he,hq,hd.2.2.2,hp.2.2.2] with r hr hr' hd₁ hd₂
        rw [hr,hr',inner_neg_right,inner_add_right,inner_add_left,hd₁.symm_inner hd₂]
        simp only [Pi.sub_apply,Function.comp_apply,backwards]
        ring)
  simpa only [Pi.sub_apply,Function.comp_apply,backwards,sub_self,sub_zero,
    hy.initial,hz.initial] using h

theorem dual (hy : LinearHeat T x W y) (hz : LinearHeat T c 0 z) :
    ⟪y T,c⟫_ℝ = ⟪x,z T⟫_ℝ + ∫ r, ⟪W r,z (T-r)⟫_ℝ ∂dt 0 T := by
  have h := hy.pairing hz
  simp only [Pi.zero_apply,inner_zero_right,sub_zero] at h
  linarith only [h]

theorem symmetric (hy : LinearHeat T x 0 y) (hz : LinearHeat T c 0 z) :
    ⟪y T,c⟫_ℝ = ⟪x,z T⟫_ℝ := by
  simpa using hy.dual hz

end LinearHeat
end HeatSelection
