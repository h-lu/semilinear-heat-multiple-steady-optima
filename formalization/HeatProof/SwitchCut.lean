module

public import HeatProof.SelectedStay

/-!
# A common cut between the two stationary positions on a crossing orbit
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


structure Split (h : P.Prepared w) (T : ℝ) (X : ℝ → E g) (s : ℝ) : Prop where
  frame : h.Frame T X
  positive : 0 < h.value T X
  zone : s ∈ P.zone w T
  half : (h.phase T X s).1 = -w.d/2

namespace Split
variable {h} (i : h.Split T X s)
include i

theorem bounds : 0 < s ∧ s < T := by
  have hi : s ≤ T-P.p.lag w-P.L := i.zone.2
  exact ⟨P.lpos.trans_le i.zone.1,by linarith only [hi,P.p.lag_nn w,P.lpos]⟩

theorem first : h.Separated T X true 0 s (w.d/2) := by
  intro r hr hs
  have hi : (h.phase T X r).1 ≤ (h.phase T X s).1 :=
    (i.frame.increases i.positive).monotoneOn hr i.zone hs.2
  change w.d/2 ≤ |(h.phase T X r).1-0|
  exact le_trans (by linarith only [hi,i.half]) (neg_le_abs _)

theorem second : h.Separated T X false s T (w.d/2) := by
  intro r hr hs
  have hi : (h.phase T X s).1 ≤ (h.phase T X r).1 :=
    (i.frame.increases i.positive).monotoneOn i.zone hr hs.1
  change w.d/2 ≤ |(h.phase T X r).1- -w.d|
  exact le_trans (by linarith only [hi,i.half]) (le_abs_self _)

end Split

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem splits (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u ≤ -w.d) :
    ∀ᶠ n in atTop, ∃ s, h.Split (F n) (Z n) s := by
  have hl : (h.trace u).1 < -w.d/2 := by
    change h.sigma u < -w.d/2
    linarith only [hs,w.d_pos]
  filter_upwards [i.below_zero hu (hs.trans_lt (neg_neg_of_pos w.d_pos)),
    (i.left_lim hu).fst_nhds.eventually_le_const hl] with n he hn
  have j := i.frame n
  obtain ⟨s,ht,hh⟩ := j.leg.convex.isPreconnected.intermediate_value j.start j.stop
    j.leg.cont.fst.continuousOn (show -w.d/2 ∈ Icc _ _ from
      ⟨hn,le_trans (by linarith only [w.d_pos]) j.right_pos.le⟩)
  exact ⟨s,j,he,ht,hh⟩

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
