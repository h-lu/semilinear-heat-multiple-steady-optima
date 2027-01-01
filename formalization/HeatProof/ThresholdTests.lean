module

public import HeatProof.ThresholdGraphs

/-!
# Tests at the true mean and the two initial steady points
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
open Prepared
namespace Oriented
variable {K₀ A B s t c r : ℝ} {u v : H g} {P : Settings D (enlarged K₀)}
    (o : P.Oriented A w)


theorem mean_le (hk : 0 < K₀) (hu : BoundedBy u K₀) (i : Bool) :
    mean u ≤ o.mark hk i (recenter u) ↔ o.sigma u ≤ w.location i := by
  have hh := o.mark_le hk (recentered D.hg hu) (within_band D.hg hk hu) i
  rwa [response,shift_ident] at hh

theorem mean_lt (hk : 0 < K₀) (hu : BoundedBy u K₀) (i : Bool) :
    mean u < o.mark hk i (recenter u) ↔ o.sigma u < w.location i := by
  have hh := o.mark_lt hk (recentered D.hg hu) (within_band D.hg hk hu) i
  rwa [response,shift_ident] at hh

theorem mean_eq (hk : 0 < K₀) (hu : BoundedBy u K₀) (i : Bool) :
    mean u = o.mark hk i (recenter u) ↔ o.sigma u = w.location i := by
  have hh := o.mark_eq hk (recentered D.hg hu) (within_band D.hg hk hu) i
  rwa [response,shift_ident] at hh

theorem initial_a (hk : 0 < K₀) (hu : BoundedBy w.a K₀) :
    mean w.a = o.mark hk true (recenter w.a) :=
  (o.mean_eq hk hu true).mpr (o.sigma_site o.a_bound)

theorem initial_zero (hk : 0 < K₀) :
    mean (0 : H g) = o.mark hk false (recenter 0) :=
  (o.mean_eq hk (show BoundedBy (0 : H g) K₀ by
    filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ h
    rw [h,Pi.zero_apply,abs_zero]; exact hk.le) false).mpr o.sigma_zero

end Oriented

end Settings

end Datum
end HeatSelection.Switch
