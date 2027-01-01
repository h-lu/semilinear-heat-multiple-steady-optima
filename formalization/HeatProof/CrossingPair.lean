module

public import HeatProof.EntrySigns

/-!
# Exclusion of distinct initial adjoints on the crossing side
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


theorem apart (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (hr : (h.trace u).2 ≠ 0) (hn : ∀ n, Z n 0 ≠ W n 0) :
    ∀ᶠ n in atTop, h.value (F n) (Z n) ≠ h.value (F n) (W n) := by
  obtain ⟨_,_,hc⟩ := i.compared j hu hv hr
  exact hc.mono fun n hh he => hn n (hh.equal he)

theorem crossing_pair (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (hs : h.sigma u ≤ 0) (ha : h.h.Shear P.tolerance) (hn : ∀ n, Z n 0 ≠ W n 0)
    (ho : ∀ n, |h.value (F n) (W n)| ≤ |h.value (F n) (Z n)|) : False := by
  have hh : ∀ᶠ n in atTop, 0 < h.value (F n) (W n) ∧
      h.value (F n) (W n) ≤ h.value (F n) (Z n) := by
    filter_upwards [i.positive hu hs,j.positive hv hs] with n hi hj
    exact ⟨hj,by simpa only [abs_of_pos hi,abs_of_pos hj] using ho n⟩
  by_cases hr : (h.trace u).2 = 0
  · obtain ⟨b,hb⟩ := (h.trace_velocity (i.bound_start hu)).mp hr
    have hd : ∀ᶠ n in atTop, h.ComparedFast (F n) (Z n) (W n) := by
      filter_upwards [i.launch hu hb,j.launch hv hb,i.long.eventually h.ready] with n hx hy ht
      obtain ⟨R,hl⟩ := (i.frame n).link (j.frame n) ((hu n).trans (hv n).symm)
      exact hl.fast ht hx hy
    apply i.fast_order j hu hv hb ha _ hd
    filter_upwards [hh,hd] with n hk hd
    exact ⟨hk.1,hk.2.lt_of_ne (fun he => hn n (hd.equal he.symm))⟩
  have hl : h.sigma u < 0 :=
    hs.lt_of_ne (fun he => hr ((h.trace_velocity (i.bound_start hu)).mpr ⟨false,he⟩))
  apply i.regular_positive j hu hv hr hl
  filter_upwards [hh,i.apart j hu hv hr hn] with n hk he
  exact hk.2.lt_of_ne he.symm

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
