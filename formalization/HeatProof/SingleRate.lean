module

public import HeatProof.HorizonContinuity

/-!
# The nonzero value correction at the ordinary and exceptional single-residence rates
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


theorem value_asymptotic {W : H g → ℝ} (hl : ValueLimit w.task W)
    (hu : BoundedBy u K) (hs : -w.d < h.sigma u) :
    SingleRate w.task W u (h.exponent u) := by
  obtain ⟨a,ha,hh⟩ := h.slope_limit hu hs
  have ht : Tendsto (w.excess u) atTop (𝓝 (W u)) := by
    have hi := hl.point u
    simp only [reduced,show rho w.task = HeatSelection.m w.task from h.h.valid.mean] at hi
    exact hi
  have hc : ContinuousOn (w.excess u) (Ici 0) :=
    (w.model.value_time_cont u).sub (continuousOn_const.mul continuousOn_id)
  have hr := h.exponent_pos u
  exact ⟨a/h.exponent u,div_ne_zero ha hr.ne',UpperTouch.asymptotic hr hc ht hh⟩

theorem single_rate {W : H g → ℝ} (hl : ValueLimit w.task W)
    (hu : BoundedBy u K) (hs : -w.d < h.sigma u) :
    SingleRate w.task W u (if h.sigma u = 0 then 2*w.rate false else w.rate false) := by
  have hh := h.value_asymptotic hl hu hs
  rwa [exponent,multiplier,ite_mul,one_mul] at hh

end Prepared

end Settings

end Datum
end HeatSelection.Switch
