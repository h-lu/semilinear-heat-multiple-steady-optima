module

public import HeatProof.RatioBound

/-!
# Stability of the transverse gap at nonzero wells
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}

namespace Fits
variable (h : b.Fits w)


def Stable : Prop := ∀ x y : H g, Dirichlet x y → ⟪x,w.A⟫_ℝ = 0 →
  (b.gap/2)*‖x‖^2 ≤ ⟪x,x-y⟫_ℝ - ⟪x,h.W x⟫_ℝ

theorem stable {δ : ℝ} (ha : WallBound (w.A+D.Y) δ) (hr : WallBound (w.R+D.P) δ)
    (ht : δ*(1+b.top)/b.c+w.ε+‖w.A+D.Y‖^2 ≤ b.gap/2) : h.Stable := by
  intro x y hd ho
  have h₁ := (real_inner_le_norm x (h.W x-b.potential x)).trans
    (mul_le_mul_of_nonneg_left (h.W_error ha hr x) (norm_nonneg _))
  rw [inner_sub_right] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (w.A+D.Y)) 2
  rw [sq_abs,inner_add_right,ho,zero_add,mul_pow] at h₂
  linarith only [b.control hd,h₁,h₂,mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x‖)]

end Fits
end Datum.Bounds

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {u : U g}

theorem AxisLimit.stable (h : AxisLimit w u) (b : Bounds D) :
    ∀ᶠ n in atTop, ∃ h : b.Fits (w n), h.Stable := by
  let δ := b.gap/4*b.c/(1+b.top)
  have hp := add_pos one_pos b.top_pos
  have hδ : 0 < δ := div_pos (mul_pos (by have := b.gap_pos; positivity) b.pos) hp
  have he : δ*(1+b.top)/b.c = b.gap/4 := by
    unfold δ
    rw [div_mul_cancel₀ _ hp.ne',mul_div_cancel_right₀ _ b.pos.ne']
  have ht := h.a.strong.add (tendsto_const_nhds (x := D.Y))
  rw [neg_add_cancel] at ht
  have hε : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := h.small
  have hb := hε.add (ht.norm.pow 2)
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hb
  filter_upwards [h.state_wall δ hδ,h.costate_wall δ hδ,h.fits b,
    hb.eventually_le_const (by have := b.gap_pos; exact (by linarith : 0 < b.gap/4))]
    with n ha hr hf hn
  refine ⟨hf,hf.stable ha hr ?_⟩
  change (w n).ε+‖(w n).A+D.Y‖^2 ≤ _ at hn
  linarith only [hn,he]

theorem stable_small (b : Bounds D) :
    ForSmall (fun w => ∃ h : b.Fits w, h.Stable) := forSmall fun _ h => h.stable b

end Datum
end HeatSelection.Switch
