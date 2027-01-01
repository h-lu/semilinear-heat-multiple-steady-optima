module

public import HeatProof.LinkedCuts

/-!
# Closing the comparison through the maximum on the common interval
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

namespace Prepared
variable {P} (h : P.Prepared w)

namespace Linked
variable {h} {R M A₀ : ℝ} (i : h.Linked T R X Y)
include i


theorem nonneg : 0 ≤ R := i.entry.pair.nonneg

theorem spread_pos : 0 < spread P := add_pos_of_pos_of_nonneg
  (one_pos.trans_le i.entry.pair.large)
  (mul_nonneg (by norm_num) (zero_le_one.trans (P.d.coeff_large P.dpos)))

theorem at_left (hm : R ≤ M) (ha : ‖X P.L-Y P.L‖ ≤ M)
    (hb : ‖h.left T X-h.left T Y‖ ≤ M) (ht : t ∈ Icc P.L (P.L+P.span w T)) :
    ‖X t-Y t‖ ≤ spread P*M*Real.exp (P.δ*P.span w T) := by
  have hh : t-P.L ∈ uIcc 0 (P.span w T) := by
    rw [uIcc_of_le i.one.span_nn]
    exact ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩
  have he := i.entry.pair.norm_le (by rwa [add_zero]) hb hm hh
  rw [add_sub_cancel] at he
  refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ P.dpos.le)) (mul_nonneg i.spread_pos.le (i.nonneg.trans hm)))
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith only [ht.2]

theorem at_right (hm : R ≤ M) (ha : ‖X (P.finish w T)-Y (P.finish w T)‖ ≤ M)
    (hb : ‖h.right T X-h.right T Y‖ ≤ M)
    (ht : t ∈ Icc (P.L+P.span w T) (P.finish w T)) :
    ‖X t-Y t‖ ≤ spread P*M*Real.exp (P.δ*P.span w T) := by
  have hh : t-P.finish w T ∈ uIcc 0 (-(P.span w T)) := by
    rw [uIcc_of_ge (neg_nonpos.mpr i.one.span_nn)]
    exact ⟨by unfold span at *;linarith only [ht.1],sub_nonpos.mpr ht.2⟩
  have he := i.exit.pair.norm_le (by rwa [add_zero]) hb hm hh
  rw [add_sub_cancel] at he
  refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ P.dpos.le)) (mul_nonneg i.spread_pos.le (i.nonneg.trans hm)))
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
  change t ∈ Icc (P.L+((P.finish w T-P.L)/2)) (P.finish w T) at ht
  unfold span
  linarith only [ht.1]

theorem coupling (hm : R ≤ M)
    (hl : EntryBound P.L X Y (h.left T X) (h.left T Y) M)
    (hr : max ‖X (P.finish w T)-Y (P.finish w T)‖ ‖h.right T X-h.right T Y‖ ≤ M) :
    R ≤ attenuation P w T*M := by
  obtain ⟨t,ht,he⟩ := i.peak
  have hh : ‖X t-Y t‖ ≤ spread P*M*Real.exp (P.δ*P.span w T) := by
    rcases le_total t (P.L+P.span w T) with hx|hx
    · exact i.at_left hm (hl.1 _ (right_mem_Icc.mpr P.lpos.le)) hl.2 ⟨ht.1,hx⟩
    exact i.at_right hm (max_le_iff.mp hr).1 (max_le_iff.mp hr).2 ⟨hx,ht.2⟩
  rw [he,attenuation]
  apply le_trans (mul_le_mul_of_nonneg_left hh
    (mul_pos i.one.strip.factor_pos (Real.exp_pos _)).le)
  exact le_of_eq (by unfold farScale;ring)

end Linked

end Prepared

end Settings

end Datum
end HeatSelection.Switch
