module

public import HeatProof.GroundResidual

/-!
# Positive gap off the principal state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


variable {W : Op g} {c : ℝ}

namespace Ground
variable (h : Ground A W c)
include h


theorem on_sphere (hg : Allowed g) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : H g, ‖x‖ = 1 →
      k ≤ ‖x-greenMap hg (W x)‖ + |⟪x,A⟫_ℝ| := by
  by_contra! hn
  choose X hX hr using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  let Z := fun n => greenMap hg (W (X n))
  have hZ : ∀ n, ‖Z n-W (X n)‖ ≤ 2*‖W‖ := by
    intro n
    have hb := W.le_opNorm (X n)
    rw [hX,mul_one] at hb
    exact (norm_sub_le _ _).trans ((add_le_add ((green_norm hg _).trans hb) hb).trans_eq
      (two_mul _).symm)
  obtain ⟨z,σ,hσ,hz⟩ := dirichlet_subseq hg (u := Z)
    (fun n => green_graph hg (W (X n))) hZ
  have h₁ : Tendsto (fun n => X n-Z n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hr n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂ : Tendsto (fun n => ⟪X n,A⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hr n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (X ∘ σ) atTop (𝓝 z) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      (h₁.comp hσ.tendsto_atTop).add hz
  have he : greenMap hg (W z) = z := tendsto_nhds_unique
    ((greenMap hg).continuous.continuousAt.tendsto.comp
      (W.continuous.continuousAt.tendsto.comp ht)) hz
  have ho : ⟪z,A⟫_ℝ = 0 := tendsto_nhds_unique (ht.inner tendsto_const_nhds)
    (h₂.comp hσ.tendsto_atTop)
  have hm : ‖z‖ = 1 := tendsto_nhds_unique ht.norm
    (tendsto_const_nhds.congr fun n => (hX _).symm)
  rw [h.simple hg he ho,norm_zero] at hm
  exact zero_ne_one hm

theorem transverse (hg : Allowed g) :
    ∃ k : ℝ, 0 < k ∧ ∀ x y : H g, Dirichlet x y →
      k*‖x‖^2 ≤ (⟪x,x-y⟫_ℝ - ⟪x,W x⟫_ℝ) + ⟪x,A⟫_ℝ^2 := by
  obtain ⟨k,hk,hs⟩ := h.on_sphere hg
  refine ⟨k^2/2,by positivity,fun x y hd => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have hh := hs (‖x‖⁻¹ • x) (by rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])
  rw [map_smul,map_smul,← smul_sub,norm_smul_of_nonneg (by positivity),real_inner_smul_left,
    abs_mul,abs_of_pos (inv_pos.mpr hn),← mul_add,le_inv_mul_iff₀ hn] at hh
  have ht := sq_le_sq₀ (mul_pos hn hk).le (by positivity) |>.mpr hh
  rw [add_sq,mul_pow,sq_abs] at ht
  have hl := sq_nonneg (‖x-greenMap hg (W x)‖-|⟪x,A⟫_ℝ|)
  rw [sub_sq,sq_abs] at hl
  linarith only [ht,hl,h.residual hg hd]

end Ground
end Picone
end HeatSelection.Switch
