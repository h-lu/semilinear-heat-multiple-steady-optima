module

public import HeatProof.OuterMotion

/-!
# An excursion to the right of both wells must reach the right endpoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l


variable {η c : ℝ}

omit l in
theorem max_derivative {f : ℝ → ℝ} {u : ℝ} (ht : t ∈ Icc s r)
    (hs : s < t) (hm : IsMaxOn f (Icc s r) t) (hd : HasDerivAt f u t) : 0 ≤ u := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hs)] with y hy
  have hi : t+y ∈ Icc s r := ⟨by linarith only [hy.1],by linarith only [hy.2,ht.2]⟩
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hy.2.le) (sub_nonpos.mpr (hm hi))

theorem to_right (u : h.Flat η) (hi : Icc s t ⊆ S) (hr : r ∈ Icc s t) (hc : 0 < c)
    (hs : (z s).1 < c) (hx : c ≤ (z r).1)
    (he : -(m.coef/16*(c^2)^2) ≤ h.energy (z r)) :
    c ≤ (z t).1 ∧ c^2/(2*ratio m) ≤ (z t).2 := by
  obtain ⟨j,hj,hmax⟩ := isCompact_Icc.exists_isMaxOn (show (Icc s t).Nonempty from ⟨r,hr⟩)
    l.cont.fst.continuousOn
  have hh : c ≤ (z j).1 := hx.trans (hmax hr)
  have hl := hj.1.lt_of_ne (fun h => hs.not_ge (h.symm ▸ hh))
  have hd := max_derivative hj hl hmax (l.qderiv j)
  rw [l.conserve (hi hr) (hi hj)] at he
  obtain ⟨hv,hv'⟩ := u.rightward (l.pos_le (hi hj)) (l.vel_le (hi hj)) hc hh he hd
  rcases hj.2.eq_or_lt with h'|h'
  · rwa [← h',and_iff_right hh]
  have hz := (hmax.isLocalMax (Icc_mem_nhds hl h')).hasDerivAt_eq_zero (l.qderiv j)
  exact (hv'.ne' hz).elim

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
