module

public import HeatProof.FastOrder

/-!
# Energy signs at each fixed initial state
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


theorem trace_velocity (hu : BoundedBy u K) :
    (h.trace u).2 = 0 ↔ ∃ b : Bool, h.sigma u = w.location b := by
  constructor
  · intro he
    have ht := h.trace_incoming hu
    have hv := h.flat.above (show |(h.trace u).1| ≤ h.h.extent from
      (norm_fst_le _).trans ht.inside) (show |(h.trace u).2| ≤ h.h.extent from
      (norm_snd_le _).trans ht.inside) ht.energy.ge
    rw [he,abs_zero,mul_zero,abs_nonpos_iff,wellsProduct,mul_eq_zero] at hv
    rcases hv with hx|hx
    · exact ⟨false,hx⟩
    exact ⟨true,eq_neg_of_add_eq_zero_left hx⟩
  rintro ⟨b,hb⟩
  rw [h.trace_at hu hb]

theorem trace_negative (hu : BoundedBy u K) (hs : 0 < h.sigma u) : (h.trace u).2 < 0 := by
  apply lt_of_le_of_ne ((h.trace_incoming hu).right hs.le)
  intro hn
  obtain ⟨b,hb⟩ := (h.trace_velocity hu).mp hn
  exact hs.not_ge (hb.trans_le (Oriented.location_in w b).2)

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem bound_start (hu : ∀ n, (Z n 0).1 = u) : BoundedBy u K :=
  hu 0 ▸ (i.frame 0).best.state

theorem launch {b : Bool} (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = w.location b) :
    ∀ᶠ n in atTop, h.Departure b (h.left (F n) (Z n)) := by
  filter_upwards [i.long.eventually (h.departures (i.bound_start hu) hs)] with n hn
  exact hn _ (i.frame n) (hu n)

theorem positive (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u ≤ 0) :
    ∀ᶠ n in atTop, 0 < h.value (F n) (Z n) := by
  rcases hs.eq_or_lt with hh|hh
  · exact (i.launch (b := false) hu hh).mono fun _ hd => hd.crossing
  exact i.below_zero hu hh

theorem negative (hu : ∀ n, (Z n 0).1 = u) (hs : 0 < h.sigma u) :
    ∀ᶠ n in atTop, h.value (F n) (Z n) < 0 := by
  filter_upwards [(i.left_lim hu).snd_nhds.eventually_lt_const
    (h.trace_negative (i.bound_start hu) hs)] with n hn
  exact (i.frame n).falling hn

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
