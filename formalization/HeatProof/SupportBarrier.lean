module

public import HeatProof.SupportOrder

/-!
# Comparing the value with decaying exponential functions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace UpperTouch
variable {f g : ℝ → ℝ} {s t T a b c k r v u : ℝ}


def barrier (r v t : ℝ) := v/Real.exp (r*t)

theorem barrier_deriv (r v t : ℝ) :
    HasDerivAt (barrier r v) (-r*v/Real.exp (r*t)) t := by
  have hh := (hasDerivAt_const t v).div ((hasDerivAt_id' t).const_mul r).exp
    (Real.exp_pos _).ne'
  convert hh using 1
  · rfl
  field_simp
  ring

theorem barrier_vanish (hr : 0 < r) (v : ℝ) : Tendsto (barrier r v) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr))

theorem sub_cont (hc : ContinuousOn f (Ici T)) (_ha : T ≤ a) (r v : ℝ) :
    ContinuousOn (fun t => f t-barrier r v t) (Icc T a) :=
  (hc.mono Icc_subset_Ici_self).sub
    (fun t _ => (barrier_deriv _ _ t).continuousAt.continuousWithinAt)

theorem lower (hr : 0 < r) (hc : ContinuousOn f (Ici T)) (hl : Tendsto f atTop (𝓝 u))
    (hh : ∀ t ≥ T, ∃ k, UpperTouch f t k ∧ k*Real.exp (r*t) < -r*v) :
    v ≤ (f T-u)*Real.exp (r*T) := by
  have hv := hl.sub (barrier_vanish hr v)
  rw [sub_zero] at hv
  have hi : u ≤ f T-barrier r v T := by
    apply le_of_tendsto hv
    filter_upwards [eventually_ge_atTop T] with a ha
    apply decreasing ha (sub_cont hc ha _ _)
    intro t ht
    obtain ⟨k,hk,he⟩ := hh t ht.1
    exact ⟨_,hk.sub (barrier_deriv _ _ _),sub_neg.mpr ((lt_div_iff₀ (Real.exp_pos _)).mpr he)⟩
  exact (div_le_iff₀ (Real.exp_pos _)).mp (le_sub_comm.mp hi)

theorem upper (hr : 0 < r) (hc : ContinuousOn f (Ici T)) (hl : Tendsto f atTop (𝓝 u))
    (hh : ∀ t ≥ T, ∃ k, UpperTouch f t k ∧ -r*v < k*Real.exp (r*t)) :
    (f T-u)*Real.exp (r*T) ≤ v := by
  have hv := hl.sub (barrier_vanish hr v)
  rw [sub_zero] at hv
  have hi : f T-barrier r v T ≤ u := by
    apply ge_of_tendsto hv
    filter_upwards [eventually_ge_atTop T] with a ha
    apply increasing ha (sub_cont hc ha _ _)
    intro t ht
    obtain ⟨k,hk,he⟩ := hh t ht.1
    exact ⟨_,hk.sub (barrier_deriv _ _ _),sub_pos.mpr ((div_lt_iff₀ (Real.exp_pos _)).mpr he)⟩
  exact (le_div_iff₀ (Real.exp_pos _)).mp (sub_le_comm.mp hi)

end UpperTouch
end HeatSelection
