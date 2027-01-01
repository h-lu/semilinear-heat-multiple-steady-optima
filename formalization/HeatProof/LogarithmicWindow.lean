module

public import HeatProof.TerminalVariation

/-!
# Absorption over the actual terminal translation time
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
variable {D : Datum g} {K T L U C R M a b s t r z l : ℝ} {w : D.Well}
    {X Y F : ℝ → E g} {S I : Set ℝ}


variable {W : ℕ → D.Well} (p : Mode g)

theorem Small.lag_power (h : Small W) (k : ℕ) :
    Tendsto (fun n => (W n).ε*(p.lag (W n))^k) atTop (𝓝 0) := by
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((p.lag_top h).const_mul_atTop p.pos)).div_const (p.rate^k)
  rw [zero_div] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  change (p.rate*p.lag (W n))^k*Real.exp (-(p.rate*p.lag (W n)))/p.rate^k = _
  rw [Real.exp_neg,p.lag_identity,inv_inv,mul_pow]
  have hp := p.pos
  field_simp

theorem Small.lag_linear (h : Small W) (L : ℝ) :
    Tendsto (fun n => (W n).ε*(p.lag (W n)+L)) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => (W n).ε) atTop (𝓝 0) := h
  simpa only [pow_one,mul_add,zero_mul,add_zero] using
    ((h.lag_power p 1).add (hw.mul_const L))

theorem Small.lag_square (h : Small W) (L : ℝ) :
    Tendsto (fun n => (W n).ε*(p.lag (W n)+L)^2) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => (W n).ε) atTop (𝓝 0) := h
  have hh := ((h.lag_power p 2).add ((h.lag_power p 1).mul_const (2*L))).add (hw.mul_const (L^2))
  simp only [zero_mul,add_zero] at hh
  exact hh.congr' (Eventually.of_forall fun n => by ring)

namespace Current
variable (j : Current D K)

theorem free_small (L : ℝ) (hR : 0 < R) : ForSmall (D := D) (fun w =>
    ∀ ⦃X F : ℝ → E g⦄ ⦃S : Set ℝ⦄ ⦃s t : ℝ⦄, Variation D K w.ε S X F →
      Icc s t ⊆ S → s ≤ t → t-s = p.lag w+L → (X t).2 = 0 → j.B (X s) ≤ R*‖X s‖^2) := by
  apply forSmall
  intro W hw
  have he : Tendsto (fun n => (W n).ε) atTop (𝓝 0) := hw.small
  have h₁ := he.const_mul (2*j.C)
  have h₂ := (hw.small.lag_square p L).const_mul (4*j.price)
  have h₃ := ((hw.small.lag_linear p L).const_mul (4*j.price)).mul_const (‖D.read‖^2)
  simp only [mul_zero,zero_mul] at h₁ h₂ h₃
  filter_upwards [h₁.eventually_le_const one_pos,h₂.eventually_le_const one_pos,
    h₃.eventually_le_const hR] with n hs hl hk X F S s t h hi ht ht' hx
  rw [← ht',← mul_assoc] at hl hk
  have hd := pow_le_pow_left₀ (norm_nonneg _) (D.read.le_opNorm (X s)) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hd
  refine (j.free h hi ht hx hs hl).trans ?_
  have hp := j.price_pos
  have hn := sub_nonneg.mpr ht
  have hf := (W n).ep
  apply (mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*j.price*(W n).ε*(t-s) by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

end Current

end Datum
end HeatSelection.Switch
