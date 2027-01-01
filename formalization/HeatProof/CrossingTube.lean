module

public import HeatProof.InteriorTransfer

/-!
# Uniform approach to a well on the side separated from the other one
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


def Separated (h : P.Prepared w) (T : ℝ) (X : ℝ → E g) (b : Bool) (s t c : ℝ) :=
  ∀ r ∈ P.zone w T, r ∈ Icc s t → c ≤ |(h.phase T X r).1-w.location (!b)|

theorem wait_bound (m : P.b.Margin) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ A in atTop, 0 < A ∧ ∀ q : ℝ, c*|q|/(2*ratio m)*A ≤ 1 → |q| ≤ e/(2*ratio m) := by
  have hp := ratio_pos m
  let B := c*(e/(2*ratio m))/(2*ratio m)
  have hb : 0 < B := by unfold B;positivity
  filter_upwards [eventually_gt_atTop (1/B)] with A hA
  have hA' := (by positivity : 0 < 1/B).trans hA
  refine ⟨hA',fun q hq => ?_⟩
  by_contra! hh
  have hl : B ≤ c*|q|/(2*ratio m) := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh.le hc.le) (by positivity)
  exact ((div_lt_iff₀' hb).mp hA).not_ge
    ((mul_le_mul_of_nonneg_right hl hA'.le).trans hq)

theorem crossing_tube (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ A in atTop, ∀ᶠ T in atTop, ∀ X, h.Frame T X → 0 < h.value T X →
      ∀ b s t, 0 ≤ s → t ≤ T → h.Separated T X b s t c →
        CloseOn w b X s t (marginLength P w A) e := by
  obtain ⟨R,hR,hh⟩ := h.transfer he
  have hk : 0 < D.inertia/4*(R/2)^2 := by have := D.inertia_pos;positivity
  filter_upwards [hh,wait_bound P.m hc hR] with A hA hs
  filter_upwards [h.vanishing hk] with T ht X i hp b s t hs' ht' hf r hr
  obtain ⟨hi,hj⟩ := with_margin P w hs.1.le (T := T) (t := r)
    ⟨by linarith only [hr.1,hs'],by linarith only [hr.2,ht']⟩
  apply hA i b r hi hj
  refine h.flat.quiet_at b (i.leg.inside _ hi) hR (hs.2 _ ?_)
    ((i.conserve hi).trans_le ((le_abs_self _).trans (ht _ i).le))
  have hm := le_min_iff.mp hj
  have hl : Icc (r-A) (r+A) ⊆ P.zone w T :=
    Icc_subset_Icc (by linarith only [hm.1]) (by linarith only [hm.2])
  have hn : Icc (r-A) (r+A) ⊆ Icc s t := by
    unfold marginLength at hr
    exact Icc_subset_Icc (by linarith only [hr.1,P.lpos,P.p.lag_nn w])
      (by linarith only [hr.2,P.lpos,P.p.lag_nn w])
  exact i.leg.draw h.flat b hc hs.1 hl (by simp) ((i.conserve hi).symm ▸ hp)
    (i.rising hp hi) (fun z hz => hf z (hl hz) (hn hz))

end Prepared

end Settings

end Datum
end HeatSelection.Switch
