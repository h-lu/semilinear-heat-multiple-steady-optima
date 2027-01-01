module

public import HeatProof.RemoteFactors

/-!
# The exponentially small comparison error is negligible at either fast entry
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

namespace Frame
variable {h} (i : h.Frame T X)
include i


theorem transit_bound (b : Bool) :
    P.out ≤ P.flightFactor*‖h.left T X-(w.location b,0)‖*
      Real.exp (P.δ*(P.finish w T-P.L)) := by
  have hh := h.h.flight_bound (h.left T X) (w.location b,0) (P.finish w T-P.L)
  rw [abs_of_nonneg (sub_nonneg.mpr i.strip.ordered),flight_fixed,
    show h.h.flight (h.left T X) (P.finish w T-P.L) = h.right T X from i.leg.recover _ _] at hh
  have hp : w.location b ≤ 0 := (Oriented.location_in w b).2
  refine le_trans ?_ ((norm_fst_le _).trans hh)
  rw [Prod.fst_sub,Real.norm_eq_abs]
  exact i.loc.1.trans ((le_sub_iff_add_le.mpr (add_le_of_nonpos_right hp)).trans (le_abs_self _))

theorem misses_site (b : Bool) : 0 < ‖h.left T X-(w.location b,0)‖ := by
  refine (norm_nonneg _).lt_of_ne ?_
  intro he
  have hv := i.transit_bound b
  rw [← he,mul_zero,zero_mul] at hv
  exact P.opos.not_ge hv

end Frame

theorem negligible (hc : 0 < c) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → ∀ b : Bool,
      P.remote (P.span w T) ≤ c*‖h.left T X-(w.location b,0)‖ := by
  have hh := (P.span_rem w).mul_const P.flightFactor
  rw [zero_mul] at hh
  filter_upwards [hh.eventually_le_const (mul_pos hc P.opos)] with T ht X i b
  apply le_of_mul_le_mul_right _ P.opos
  have he := mul_le_mul_of_nonneg_right ht (norm_nonneg (h.left T X-(w.location b,0)))
  linarith only [he,mul_le_mul_of_nonneg_left (i.transit_bound b) (P.remote_pos (P.span w T)).le]

end Prepared

end Settings

end Datum
end HeatSelection.Switch
