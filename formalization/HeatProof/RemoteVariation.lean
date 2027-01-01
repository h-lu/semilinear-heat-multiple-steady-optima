module

public import HeatProof.InitialVariation

/-!
# Vanishing of bounded variations between a decaying past and the actual terminal layer
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
variable {D : Datum g} {K M L R s t δ : ℝ} {W : ℕ → D.Well} {J : ℕ → ℝ → E g}
    {S : Set ℝ} (j : Current D K)


def Fades (J : ℕ → ℝ → E g) := ∀ R η : ℝ, 0 < η → ∃ s ≤ R, ∀ᶠ n in atTop, ‖J n s‖ ≤ η

def FreeEnd (W : ℕ → D.Well) (K L : ℝ) (p : Mode g) (J : ℕ → ℝ → E g) :=
  ∀ᶠ n in atTop, (∃ F, Variation D K (W n).ε (Icc 0 (p.lag (W n)+L)) (J n) F) ∧
    (J n (p.lag (W n)+L)).2 = 0

namespace BoundedVariation
variable {p : Mode g} (h : BoundedVariation W K M (Iic 0) J)
include h

theorem upper (he : FreeEnd W K L p J) (hl : 0 ≤ L) (hd : 0 < δ) :
    ∀ᶠ n in atTop, j.B (J n 0) ≤ δ := by
  have hn := h.nonneg
  let z := δ/(1+M^2)
  have hz : 0 < z := by unfold z;positivity
  filter_upwards [he,(j.free_small p L hz).on_seq h.small,h.arc _ self_mem_Iic _ self_mem_Iic le_rfl]
    with n h₁ h₂ h₃
  obtain ⟨⟨F,hf⟩,hx⟩ := h₁
  refine (h₂ hf Subset.rfl (add_nonneg (p.lag_nn _) hl) (sub_zero _) hx).trans ?_
  have hm := pow_le_pow_left₀ (norm_nonneg _) (h₃.2 0 (left_mem_Icc.mpr le_rfl)) 2
  exact (mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_left zero_le_one)) hz.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

include j in
theorem remote (he : FreeEnd W K L p J) (hl : 0 ≤ L) (hf : Fades J) (ht : t ≤ 0) :
    TendstoUniformlyOn J 0 atTop (Icc t 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  have hp : 0 < η^2/4 := by positivity
  have hb : 0 ≤ j.bias := by have hc := j.pos;unfold Current.bias;positivity
  have hz : Tendsto (fun r : ℝ => j.bias*(‖D.read‖*r)^2) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun r : ℝ => j.bias*(‖D.read‖*r)^2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun r : ℝ => j.bias*(‖D.read‖*r)^2) by fun_prop).tendsto 0
    exact hr.mono_left nhdsWithin_le_nhds
  obtain ⟨z,hz',hz''⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).and
    (hz.eventually_le_const hp)).exists
  obtain ⟨s,hs,hs'⟩ := hf (t-1) z hz'
  have hu : s ≤ 0 := by linarith only [hs,ht]
  obtain ⟨δ,hd,hc⟩ := j.cost_small M (0-s) hp
  have hδ := sq_pos_of_pos hd.1
  let A := j.spanLength M (δ^2/2)
  have ha : 0 < A := j.span_pos h.nonneg (half_pos hδ)
  have hv : s-A ≤ 0 := le_trans (sub_le_self _ ha.le) hu
  filter_upwards [h.arc _ hv _ self_mem_Iic hv,h.tiny j (0-(s-A)) (half_pos hδ),
    h.upper j he hl hδ,hs'] with n hh he' hx hq r hr
  obtain ⟨⟨F,hvar⟩,hm⟩ := hh
  have hw := j.from_right hvar Subset.rfl hu hm h.nonneg hd.1 he' hx
  have hj := hw.estimate hd.1 (show r ∈ Icc s 0 from ⟨by linarith only [hs,hr.1],hr.2⟩)
    (le_refl 0) (.inl (by linarith only [hs,hd.2,hr.1]))
  have hk := pow_le_pow_left₀ (norm_nonneg _) ((D.read.le_opNorm (J n s)).trans
    (mul_le_mul_of_nonneg_left hq (norm_nonneg D.read))) 2
  rw [Real.norm_eq_abs,sq_abs] at hk
  rw [Pi.zero_apply,dist_zero_left]
  by_contra! hn
  linarith only [hj,mul_le_mul_of_nonneg_left hk hb,hz'',hc,hp,pow_le_pow_left₀ hη.le hn 2]

end BoundedVariation

end Datum
end HeatSelection.Switch
