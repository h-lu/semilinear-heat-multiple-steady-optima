module

public import HeatProof.CutSpeed

/-!
# Before a visit near either well a path on the right moves to the left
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
theorem max_from_right {f : ℝ → ℝ} {u : ℝ} (ht : t ∈ Icc s r)
    (hr : t < r) (hm : IsMaxOn f (Icc s r) t) (hd : HasDerivAt f u t) : u ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr)] with y hy
  have hi : t+y ∈ Icc s r := ⟨by linarith only [hy.1,ht.1],by linarith only [hy.2]⟩
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hy.1.le) (sub_nonpos.mpr (hm hi))

theorem from_right (u : h.Flat η) (hs : s ∈ S) (ht : t ∈ S) (hst : s ≤ t)
    (hc : 0 < c) (hx : c ≤ (z s).1) (hy : (z t).1 < c)
    (he : -(m.coef/16*(c^2)^2) ≤ h.energy (z s)) :
    (h.dynamics (z s)).1 < 0 ∧ (z s).2 < 0 := by
  obtain ⟨j,hj,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    l.cont.fst.continuousOn
  have hi := l.convex.ordConnected.out hs ht hj
  have hh : c ≤ (z j).1 := hx.trans (hmax (left_mem_Icc.mpr hst))
  have hl := hj.2.lt_of_ne (fun h => hy.not_ge (h ▸ hh))
  have hd := max_from_right hj hl hmax (l.qderiv j)
  have hn : (h.dynamics (z j)).1 < 0 := by
    by_contra! he'
    rw [l.conserve hs hi] at he
    exact hd.not_gt (u.rightward (l.pos_le hi) (l.vel_le hi) hc hh he he').2
  have hj' : s = j := hj.1.eq_or_lt.resolve_right (fun h =>
    hn.not_ge (max_derivative hj h hmax (l.qderiv j)))
  subst j
  have hm : c^2 ≤ |wellsProduct w (z s).1| :=
    (pow_le_pow_left₀ hc.le hx 2).trans ((show (z s).1^2 ≤ wellsProduct w (z s).1 by
      unfold wellsProduct
      linarith only [mul_pos (hc.trans_le hx) w.d_pos]).trans (le_abs_self _))
  refine ⟨hn,?_⟩
  by_contra! hv
  have hu := abs_le.mp (u.away (l.pos_le hs) (l.vel_le hs) (sq_pos_of_pos hc) hm he).2
  rw [abs_of_nonneg hv] at hu
  linarith only [hu,hn,hv]

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
