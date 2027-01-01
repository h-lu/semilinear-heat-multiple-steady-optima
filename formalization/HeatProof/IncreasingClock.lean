module

public import HeatProof.RegularClock

/-!
# Position as the time coordinate on positive energy levels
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

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u


theorem up (hx : ‖x‖ ≤ h.extent) (he : 0 ≤ h.energy x) (hv : 0 < x.2) :
    0 < position (h.dynamics x) :=
  (u.direction (q := x.1) (v := x.2) ((norm_fst_le x).trans hx)
    ((norm_snd_le x).trans hx) he).1.mpr hv

theorem faster (hx : ‖x‖ ≤ h.extent) (hy : ‖y‖ ≤ h.extent)
    (he : 0 ≤ h.energy y) (hf : h.energy y < h.energy x)
    (hv : 0 < x.2) (hh : position x = position y) :
    position (h.dynamics y) < position (h.dynamics x) := by
  rcases x with ⟨q,v⟩
  rcases y with ⟨r,s⟩
  change q = r at hh
  subst r
  apply u.speed_mono q
  by_contra! hle
  rcases hle.eq_or_lt with hvs|hvs
  · subst s;exact lt_irrefl _ hf
  exact hf.not_ge (u.larger_vertical ((norm_fst_le _).trans hx) ((norm_snd_le _).trans hx)
    ((norm_snd_le _).trans hy) (he.trans hf.le) hv hvs).le

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
