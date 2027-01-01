module

public import HeatProof.ShiftScale

/-!
# An almost stationary relative position at the cut forces rapid decay on a fixed window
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


open Well
variable {M C : ℝ}

theorem prefix_bound (hr : 0 < r) (he : M ≤ r) (hs : P.length ≤ s)
    (hi : h.h.Entry K P.L P.τ P.θ s M X Y x y)
    (hx : ‖x‖ ≤ P.R) (hy : ‖y‖ ≤ P.R)
    (hu : BoundedBy (deltaPath r⁻¹ X Y 0).1 C) (hd : ‖x-y‖ ≤ r) :
    EntryBound P.L X Y x y (r*P.prefixFactor C) := by
  have h₀ := hu.norm_le
  rw [deltaPath,Prod.smul_fst,Prod.fst_sub,norm_smul_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_le_iff₀ hr] at h₀
  have h₁ : |x.2-y.2| ≤ r := (norm_snd_le _).trans hd
  apply (h.angle hi hs (hx.trans h.narrow.within) (hy.trans h.narrow.within)).mono
  rw [prefixFactor,mul_add,mul_one,← mul_div_assoc,mul_add,mul_one]
  exact add_le_add he (div_le_div_of_nonneg_right (add_le_add h₀ h₁) P.cpos.le)

theorem tail_bound (hr : 0 < r) (hc : 0 ≤ C) (he : M ≤ r)
    (hi : h.h.Entry K P.L P.τ P.θ s M X Y x y)
    (hp : EntryBound P.L X Y x y (r*P.prefixFactor C))
    (hd : ‖x-y‖ ≤ r*P.cutoffRatio B) (ht : t ∈ Icc P.L (P.L+s)) (hb : t ≤ B) :
    ‖deltaPath r⁻¹ X Y t‖ ≤ P.shiftFactor C*Real.exp (-P.θ*t) := by
  have hx := hp.1 _ (right_mem_Icc.mpr P.lpos.le)
  have hk := he.trans (le_mul_of_one_le_right hr.le (P.prefix_large hc))
  have hm : t-P.L ∈ uIcc 0 s := by
    rw [uIcc_of_le hi.length]
    exact ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩
  have hh := hi.pair.estimate (by simpa only [add_zero] using hx) hp.2 hk hm
  rw [add_sub_cancel,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  apply delta_le hr
  apply (norm_le_norm_sub_add _ (h.h.shadow x (t-P.L)-h.h.shadow y (t-P.L))).trans
  rw [P.shift_eq,max_eq_right (show 1 ≤ P.tailFactor from hi.pair.large),
    add_mul,mul_add]
  refine add_le_add (hh.trans_eq (by unfold tailFactor;ring)) ?_
  apply (h.h.shadow_bound _ _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have hj := zero_le_one.trans (P.d.coeff_large P.dpos)
  have hu := mul_le_mul_of_nonneg_left
    (P.cutoff_cancel (t := t-P.L) ((sub_le_self _ P.lpos.le).trans hb))
    (show 0 ≤ 6*P.d.coeff P.δ*r by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 6*P.d.coeff P.δ by positivity)) (Real.exp_pos (P.δ*(t-P.L))).le]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
