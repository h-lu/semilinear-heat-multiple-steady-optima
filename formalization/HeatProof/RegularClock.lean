module

public import HeatProof.ClockCollapse

/-!
# Time comparison for regular entrances with either sign of the energy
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

variable {p : Dial} {M J : ℝ}


theorem regular_clock (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (hr : (h.trace u).2 ≠ 0) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hn : ∀ᶠ n in atTop, h.value (F n) (Z n) ≠ h.value (F n) (W n))
    (hf : ∀ᶠ n in atTop, h.Faster (F n) (Z n) (W n) p A)
    (he : ∀ᶠ n in atTop, h.Resolves (F n) (Z n) (W n) p A M)
    (hl : 0 < p (h.h.dynamics (h.h.flight (h.trace u) A)))
    (hk : 0 < p (h.h.dynamics (h.h.flight h.goal (-A)))) : False := by
  obtain ⟨C,hC,hb⟩ := i.compared j hu hv hr
  let l := endScale P p A C
  let k := endScale P p (-A) (exitFactor P)
  let c := min (p (h.h.dynamics (h.h.flight (h.trace u) A)))
    (p (h.h.dynamics (h.h.flight h.goal (-A))))/4
  have hc : 0 < c := by unfold c;positivity
  let B := (l+k+1)/c
  have hl' : 0 ≤ l := endScale_nn P p A hC.le
  have hk' : 0 ≤ k := endScale_nn P p _ (exitFactor_pos P).le
  have hm' : c*B = l+k+1 := mul_div_cancel₀ _ hc.ne'
  have h₁ : 2*c < p (h.h.dynamics (h.h.flight (h.trace u) A)) := by
    unfold c
    linarith only [hl,min_le_left (p (h.h.dynamics (h.h.flight (h.trace u) A)))
      (p (h.h.dynamics (h.h.flight h.goal (-A))))]
  have h₂ : 2*c < p (h.h.dynamics (h.h.flight h.goal (-A))) := by
    unfold c
    linarith only [hk,min_le_right (p (h.h.dynamics (h.h.flight (h.trace u) A)))
      (p (h.h.dynamics (h.h.flight h.goal (-A))))]
  have ht := i.long.eventually (P.long w A)
  apply i.collapse (c := c) (B := B) j hu hv ha hm (by unfold B;positivity) hn hf he
  · refine i.margin_after (M := l) j ?_ (i.enter_lim hu A) ?_ hn hc
      (by linarith only [hm',hk']) h₁
    · exact ht.mono fun n hh => ⟨le_add_of_nonneg_right ha,hh⟩
    exact hb.mono fun n hh => (i.frame n).observed (j.frame n) p hh.entry.2 A
  refine i.margin_after (M := k) j ?_ (i.leave_lim A) ?_ hn hc
    (by linarith only [hm',hl']) h₂
  · exact ht.mono fun n hh => ⟨by linarith only [hh],sub_le_self _ ha⟩
  exact hb.mono fun n hh => (i.frame n).observed (j.frame n) p hh.exit (-A)

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
