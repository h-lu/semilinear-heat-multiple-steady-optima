module

public import HeatProof.EnergyTransfer

/-!
# The middle-third tracking error is negligible even at the doubled exponent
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
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}


def middleError (T : ℝ) := tracker P.b P.d P.δ P.a P.τ*Real.exp (-(P.τ/4)*T)

theorem middle_clear (w : D.Well) :
    ∀ᶠ T in atTop, ∀ s ∈ Icc (T/3) (2*T/3), s ∈ P.zone w T ∧
      T/4 ≤ clearance P.L (P.finish w T) s := by
  filter_upwards [eventually_ge_atTop (12*(P.L+P.p.lag w))] with T ht s hs
  have hn := P.p.lag_nn w
  have hl : T/4 ≤ s-P.L := by linarith only [hs.1,ht,hn]
  have hr : T/4 ≤ P.finish w T-s := by
    rw [finish,late]
    linarith only [hs.2,ht]
  exact ⟨⟨by linarith only [hl,ht,hn,P.lpos],by linarith only [hr,ht,hn,P.lpos]⟩,le_min hl hr⟩

theorem middle_decay (hc : c < P.τ/4) :
    Tendsto (fun T => P.middleError T*Real.exp (c*T)) atTop (𝓝 0) := by
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hc))).const_mul (tracker P.b P.d P.δ P.a P.τ)
  rw [mul_zero] at he
  apply he.congr
  intro T
  simp only [middleError,Function.comp_apply,id,mul_assoc,← Real.exp_add]
  ring_nf

theorem middle_vanish : Tendsto P.middleError atTop (𝓝 0) := by
  simpa only [zero_mul,Real.exp_zero,mul_one] using
    P.middle_decay (show 0 < P.τ/4 from div_pos P.tpos (by norm_num))

namespace Prepared
variable {P} (h : P.Prepared w)

theorem middle_scaled (u : H g) :
    Tendsto (fun T => P.middleError T*Real.exp (h.exponent u*T)) atTop (𝓝 0) := by
  apply P.middle_decay
  unfold exponent multiplier
  split <;> linarith only [P.fast,P.slow,P.dpos,(h.h.roots false).2]

theorem Frame.middle {h : P.Prepared w} (i : h.Frame T X) (hs : s ∈ P.zone w T)
    (hc : T/4 ≤ clearance P.L (P.finish w T) s) :
    ‖X s-h.h.restore (h.phase T X s)‖ ≤ P.middleError T := by
  apply (i.strip.close hs).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (tracker_pos P.b P.d P.δ P.apos P.tpos).le
  linarith only [mul_le_mul_of_nonneg_left hc P.tpos.le]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
