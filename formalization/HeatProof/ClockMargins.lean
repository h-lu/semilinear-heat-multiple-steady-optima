module

public import HeatProof.ClockEndpoints

/-!
# Time shifts chosen proportionally to the energy difference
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


def MarginAt (h : P.Prepared w) (T : ℝ) (X Y : ℝ → E g) (p : Dial) (s c B : ℝ) :=
  |p (h.phase T X s)-p (h.phase T Y s)| < c*B ∧
    ∀ t ∈ P.zone w T, |s-t| ≤ B → c ≤ p (h.h.dynamics (h.phase T X t))

namespace Frame
variable {h} (i : h.Frame T X)
include i

theorem marginAt {p : Dial} {M : ℝ}
    (hs : s ∈ P.zone w T)
    (hd : |p (h.phase T X s)-p (h.phase T Y s)| ≤ M*h.gap T X Y)
    (hn : h.value T X ≠ h.value T Y)
    (he : M < c*B) (hr : 2*‖p‖*(B*h.gap T X Y) ≤ c)
    (hv : 2*c ≤ p (h.h.dynamics (h.phase T X s))) :
    h.MarginAt T X Y p s c (B*h.gap T X Y) := by
  refine ⟨hd.trans_lt ?_,fun t ht hh => i.leg.speed_lower h.flat p hs ht hv
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans hr)⟩
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right he (abs_pos.mpr (sub_ne_zero.mpr hn))

end Frame

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem margin_after (j : h.Runs F W) {p : Dial} {M : ℝ} {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, a n ∈ P.zone w (F n))
    (hl : Tendsto (fun n => h.phase (F n) (Z n) (a n)) atTop (𝓝 x))
    (hd : ∀ᶠ n in atTop,
      |p (h.phase (F n) (Z n) (a n))-p (h.phase (F n) (W n) (a n))| ≤
        M*h.gap (F n) (Z n) (W n))
    (hn : ∀ᶠ n in atTop, h.value (F n) (Z n) ≠ h.value (F n) (W n))
    (hc : 0 < c) (he : M < c*B) (hv : 2*c < p (h.h.dynamics x)) :
    ∀ᶠ n in atTop, h.MarginAt (F n) (Z n) (W n) p (a n) c
      (B*h.gap (F n) (Z n) (W n)) := by
  have hr := ((i.gap_lim j).const_mul B).const_mul (2*‖p‖)
  simp only [mul_zero] at hr
  have hm := (p.continuous.comp h.h.dynamics_cont).continuousAt.tendsto.comp hl
  filter_upwards [ha,hd,hn,hr.eventually_le_const hc,hm.eventually_const_le hv]
    with n hs hg hk hu ht
  exact (i.frame n).marginAt hs hg hk he hu ht

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
