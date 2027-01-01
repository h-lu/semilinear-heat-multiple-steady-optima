module

public import HeatProof.TurnInterval

/-!
# Exclusion of distinct initial adjoints on a turning orbit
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


theorem turning_pair (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (hs : 0 < h.sigma u) (hn : ∀ n, Z n 0 ≠ W n 0)
    (ho : ∀ n, |h.value (F n) (W n)| ≤ |h.value (F n) (Z n)|) : False := by
  obtain ⟨r,hr⟩ := h.h.turning
  have hk := i.bound_start hu
  have ht := (h.trace_negative hk hs).ne
  obtain ⟨A,hA,he,hx,hy⟩ := ((eventually_ge_atTop 0).and
    ((h.turn_ends hk hs hr.pos).and ((i.confine hu hs hr.pos).and (j.confine hv hs hr.pos)))).exists
  have hd := i.apart j hu hv ht hn
  apply i.regular_clock (p := h.h.velocity false) (M := 4+4/(w.rate false)^2)
    j hu hv ht hA (by positivity) hd _ _ (hr.accel_pos he.1) (hr.accel_pos he.2)
  · filter_upwards [hd,i.negative hu hs,j.negative hv hs,hx,hy] with n hne hi hj hx hy
    have hl := ho n
    rw [abs_of_neg hi,abs_of_neg hj,neg_le_neg_iff] at hl
    intro s hs t ht
    apply hr.faster h.flat (hx _ hs) (hy _ ht)
    rw [(i.frame n).conserve (trimmed _ _ _ hA hs),(j.frame n).conserve (trimmed _ _ _ hA ht)]
    exact hl.lt_of_ne hne
  filter_upwards [hx,hy] with n hx hy t ht
  exact hr.resolve h.flat (hx t ht).2.1 (hy t ht).2.1

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
