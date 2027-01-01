module

public import HeatProof.CrossingTube

/-!
# Interior estimates for every initial state strictly above the lower threshold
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

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i


theorem stay_turn (hu : ∀ n, (Z n 0).1 = u) (hs : 0 < h.sigma u) (he : 0 < e) :
    ∀ᶠ A in atTop, ∀ᶠ n in atTop, CloseOn w false (Z n) 0 (F n) (marginLength P w A) e := by
  obtain ⟨R,hR,hh⟩ := h.transfer he
  filter_upwards [eventually_ge_atTop 0,hh,i.confine hu hs hR] with A hA hb hc
  filter_upwards [hc] with n hn t ht
  obtain ⟨hp,hq⟩ := with_margin P w hA ht
  have hj := le_min_iff.mp hq
  apply hb (i.frame n) false t hp hq
  rw [show saddle w false = 0 from rfl,sub_zero]
  exact (hn t ⟨by linarith only [hj.1],by linarith only [hj.2]⟩).2.1

theorem stay_cross (hu : ∀ n, (Z n 0).1 = u) (hs : -w.d < h.sigma u)
    (hh : h.sigma u ≤ 0) (he : 0 < e) :
    ∀ᶠ A in atTop, ∀ᶠ n in atTop, CloseOn w false (Z n) 0 (F n) (marginLength P w A) e := by
  let c := (h.sigma u+w.d)/2
  have hc : 0 < c := by unfold c;linarith only [hs]
  have hl : c-w.d < (h.trace u).1 := by
    change c-w.d < h.sigma u
    unfold c;linarith only [hs]
  filter_upwards [h.crossing_tube hc he] with A hA
  filter_upwards [i.long.eventually hA,i.positive hu hh,(i.left_lim hu).fst_nhds.eventually_const_le hl]
    with n hn hp hi
  apply hn _ (i.frame n) hp false 0 _ le_rfl le_rfl
  intro r hr _
  have hm : (h.left (F n) (Z n)).1 ≤ (h.phase (F n) (Z n) r).1 :=
    ((i.frame n).increases hp).monotoneOn (i.frame n).start hr hr.1
  change c ≤ |(h.phase (F n) (Z n) r).1- -w.d|
  exact le_trans (by linarith only [hi,hm]) (le_abs_self _)

theorem stay (hu : ∀ n, (Z n 0).1 = u) (hs : -w.d < h.sigma u) (he : 0 < e) :
    ∀ᶠ A in atTop, ∀ᶠ n in atTop, CloseOn w false (Z n) 0 (F n) (marginLength P w A) e := by
  rcases le_or_gt (h.sigma u) 0 with hh|hh
  · exact i.stay_cross hu hs hh he
  exact i.stay_turn hu hh he

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
