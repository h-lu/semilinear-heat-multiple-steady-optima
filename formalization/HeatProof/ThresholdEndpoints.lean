module

public import HeatProof.ThresholdAnchor

/-!
# Both levels are bracketed on every line of prescribed centered data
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

open Prepared
namespace Oriented
variable {P} (o : P.Oriented A w)
include o


theorem distinct (hu : BoundedBy u K) (hv : BoundedBy v K)
    (hr : 0 < r) (hg : Gap P.cone r u v) (hx : |o.sigma u| ≤ P.R/2) :
    o.sigma u ≠ o.sigma v := by
  intro hn
  have he := o.separation o.distinguishes hu hv hr hg hx (hn ▸ hx)
  rw [hn,sub_self,abs_zero] at he
  exact (mul_pos hr o.slope_pos).not_ge he

theorem separated (hu : BoundedBy u K) (hv : BoundedBy v K)
    (hg : Gap P.cone 1 u v) (hx : |o.sigma u| ≤ 2*w.d) (hy : |o.sigma v| ≤ 2*w.d) :
    2*w.d < |o.sigma u-o.sigma v| := by
  have hh : 2*w.d ≤ P.R/2 := by linarith only [o.inner]
  have hl := o.separation o.distinguishes hu hv one_pos hg (hx.trans hh) (hy.trans hh)
  rw [one_mul] at hl
  exact o.close.trans_le hl

theorem lower_end (hu : BoundedBy u K) (hg : Gap P.cone 1 0 u) :
    o.sigma u < -w.d := by
  obtain ⟨f,hf,hg',_,h₁⟩ := o.anchor
  have hn : o.sigma u < 0 := by
    by_contra! hv
    obtain ⟨t,ht,he⟩ := o.intermediate hf hu h₁.le hv
    have hp : 0 < (1-t)*P.displacement w+t*1 := by
      rcases ht.1.eq_or_lt with h|h
      · simpa only [← h,sub_zero,one_mul,zero_mul,add_zero] using P.displacement_pos w
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2)
        (P.displacement_pos w).le) (mul_pos h one_pos)
    exact o.distinct (origin P) (Params.on_segment hf hu ht) hp (hg'.segment hg ht)
      (by rw [o.sigma_zero,abs_zero];exact (half_pos P.rpos).le) (o.sigma_zero.trans he.symm)
  by_contra! hv
  have he := o.separated (origin P) hu hg (by rw [o.sigma_zero,abs_zero];have := w.d_pos;positivity)
    (abs_le.mpr ⟨by linarith only [hv,w.d_pos],by linarith only [hn,w.d_pos]⟩)
  rw [o.sigma_zero,zero_sub,abs_neg,abs_of_neg hn] at he
  linarith only [he,hv,w.d_pos]

theorem upper_end (hu : BoundedBy u K) (hg : Gap P.cone 1 u 0) :
    0 < o.sigma u := by
  obtain ⟨f,hf,hg',h₀,h₁⟩ := o.anchor
  by_contra! hn
  have hh : o.sigma u < -2*w.d := by
    by_contra! hv
    have he := o.separated hu (origin P) hg (abs_le.mpr
      ⟨by linarith only [hv],by linarith only [hn,w.d_pos]⟩)
      (by rw [o.sigma_zero,abs_zero];have := w.d_pos;positivity)
    rw [o.sigma_zero,sub_zero,abs_of_nonpos hn] at he
    linarith only [he,hv]
  obtain ⟨t,ht,he⟩ := o.intermediate hu (origin P) (hh.trans h₀).le
    (h₁.le.trans_eq o.sigma_zero.symm)
  have hb := Params.on_segment hu (origin P) ht
  have hj : u+t • ((0:H g)-u) = (1-t) • u := by
    rw [sub_smul,one_smul,zero_sub,smul_neg,sub_eq_add_neg]
  rw [hj] at he hb
  have hp := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) zero_le_one)
    (P.displacement_pos w)
  exact o.distinct hb hf hp ((hg.scale (sub_nonneg.mpr ht.2)).chain hg')
    (by rw [he,abs_of_neg h₁];linarith only [h₀,o.inner]) he

end Oriented

end Settings

end Datum
end HeatSelection.Switch
