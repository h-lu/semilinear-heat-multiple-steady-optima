module

public import HeatProof.HalfWindow

/-!
# Rigidity of bounded normalized variations with vanishing initial states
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


structure BoundedVariation (W : ℕ → D.Well) (K M : ℝ) (S : Set ℝ)
    (J : ℕ → ℝ → E g) : Prop where
  small : Small W
  nonneg : 0 ≤ M
  arc : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → ∀ᶠ n in atTop,
    (∃ F, Variation D K (W n).ε (Icc s t) (J n) F) ∧
      ∀ r ∈ Icc s t, ‖J n r‖ ≤ M

namespace BoundedVariation
variable (h : BoundedVariation W K M S J)
include h

theorem tiny (L : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, j.C*(W n).ε*M^2*L ≤ δ := by
  have he : Tendsto (fun n => (W n).ε) atTop (𝓝 0) := h.small
  have ht := ((he.const_mul j.C).mul_const (M^2)).mul_const L
  simp only [mul_zero,zero_mul] at ht
  exact ht.eventually_le_const hd

include j in
omit h in
theorem initial (h : BoundedVariation W K M (Ici 0) J)
    (hx : Tendsto (fun n => (J n 0).1) atTop (𝓝 0)) (ht : 0 ≤ t) :
    TendstoUniformlyOn J 0 atTop (Icc 0 t) := by
  have hx' := (hx.norm.pow 2).const_mul j.C
  have hr : Tendsto (fun n => D.read (J n 0)) atTop (𝓝 0) := by
    simp only [D.read_formula]
    simpa using (hx.inner tendsto_const_nhds (𝕜 := ℝ) (y := D.Y)).div_const (‖D.Y‖^2)
  have hr' := (hr.pow 2).const_mul j.bias
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hx' hr'
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  have hp : 0 < η^2/4 := by positivity
  obtain ⟨δ,hd,hc⟩ := j.cost_small M (t-0) hp
  have hδ := sq_pos_of_pos hd.1
  let A := j.spanLength M (δ^2/2)
  have ha : 0 < A := j.span_pos h.nonneg (half_pos hδ)
  have hv := add_nonneg ht ha.le
  filter_upwards [h.arc _ self_mem_Ici _ hv hv,h.tiny j (t+A-0) (half_pos hδ),
    hx'.eventually_le_const hδ,hx'.eventually_le_const hp,hr'.eventually_le_const hp]
    with n hh he hx₁ hx₂ hq r hr
  obtain ⟨⟨F,hf⟩,hm⟩ := hh
  have hw := j.from_left hf Subset.rfl ht hm h.nonneg hd.1 he hx₁
  have hj := hw.estimate hd.1 hr (sq_nonneg ‖(J n 0).1‖) (.inr le_rfl)
  rw [Pi.zero_apply,dist_zero_left]
  by_contra! hn
  linarith only [hj,hq,hx₂,hc,hp,pow_le_pow_left₀ hη.le hn 2]

end BoundedVariation

end Datum
end HeatSelection.Switch
