module

public import HeatProof.Envelope

/-!
# Chain rule for the regularized energy on a Bochner primitive
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {ε : ℝ} {s T : ℝ} {y v : Path g}

theorem envelope_hasFDeriv (hp : Model P) (he : 0 < ε) (x : H g) :
    HasFDerivAt (envelope hp he) (innerSL ℝ (yosida hp he x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have h := ((yosida_lipschitz hp he).continuous.tendsto x).sub
    (tendsto_const_nhds (x := yosida hp he x))
  rw [sub_self] at h
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ hc)] with z hz
  have hb : ‖yosida hp he z - yosida hp he x‖ ≤ c := (mem_ball_zero_iff.mp hz).le
  rw [innerSL_apply_apply,Real.norm_eq_abs,abs_of_nonneg (by
    linarith only [envelope_support hp he x z])]
  have h1 := envelope_support hp he z x
  rw [← neg_sub z x,inner_neg_right] at h1
  apply le_trans (b := ⟪yosida hp he z-yosida hp he x,z-x⟫_ℝ)
  · rw [inner_sub_left]
    linarith only [h1]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem envelope_continuous (hp : Model P) (he : 0 < ε) : Continuous (envelope hp he) :=
  continuous_iff_continuousAt.mpr fun x => (envelope_hasFDeriv hp he x).continuousAt

theorem envelope_compact_lip (hp : Model P) (he : 0 < ε) {S : Set (H g)} (hS : IsCompact S) :
    ∃ K, LipschitzOnWith K (envelope hp he) S := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (yosida_lipschitz hp he).continuous.continuousOn
  have hb (x z : H g) (hx : x ∈ S) : envelope hp he x - envelope hp he z ≤ max 0 C * dist x z := by
    have h := envelope_support hp he x z
    rw [← neg_sub x z,inner_neg_right] at h
    apply le_trans (b := ⟪yosida hp he x,x-z⟫_ℝ) (by linarith only [h])
    rw [dist_eq_norm]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_right ((hC _ hx).trans (le_max_right _ _)) (norm_nonneg _))
  refine ⟨⟨max 0 C,le_max_left _ _⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx z hz
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨hb x z hx, by rw [dist_comm];exact hb z x hz⟩

theorem Primitive.envelope_ac (hy : Primitive s T y v) (ht : s ≤ T)
    (hp : Model P) (he : 0 < ε) : AbsolutelyContinuousOnInterval (envelope hp he ∘ y) s T := by
  have h := hy.ac ht
  obtain ⟨_,hl⟩ := envelope_compact_lip hp he (isCompact_uIcc.image_of_continuousOn h.continuousOn)
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) h

theorem Primitive.envelope_deriv (hy : Primitive s T y v) (ht : s ≤ T)
    (hp : Model P) (he : 0 < ε) :
    ∀ᵐ t ∂dt s T, deriv (envelope hp he ∘ y) t = ⟪yosida hp he (y t),v t⟫_ℝ := by
  filter_upwards [hy.hasDeriv ht] with t ht'
  exact ((envelope_hasFDeriv hp he _).comp_hasDerivAt t ht').deriv

theorem Primitive.envelope_chain (hy : Primitive s T y v) (ht : s ≤ T)
    (hp : Model P) (he : 0 < ε) :
    (∫ t, ⟪yosida hp he (y t),v t⟫_ℝ ∂dt s T) =
      envelope hp he (y T) - envelope hp he (y s) := by
  rw [← integral_congr_ae (hy.envelope_deriv ht hp he),dt_integral ht]
  exact (hy.envelope_ac ht hp he).integral_deriv_eq_sub

end HeatSelection
