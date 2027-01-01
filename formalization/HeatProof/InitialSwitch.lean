module

public import HeatProof.SelectedSwitch

/-!
# The first steady well lies exactly on the exceptional switching graph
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


include o in
theorem initial_switch : Switches w.task w.a w.tuning 2 := by
  have hh : o.sigma w.a = -w.d := o.sigma_site o.a_bound
  rw [← (o.index_tie hh.le).mpr hh]
  exact o.switches o.a_bound hh.le

theorem switching (hk : 0 < K₀) (hu : BoundedBy u K₀)
    (hs : o.sigma u ≤ -w.d) :
    ∃ n : ℕ, (n = 1 ↔ mean u < o.mark hk true (recenter u)) ∧
      (n = 2 ↔ mean u = o.mark hk true (recenter u)) ∧ Switches w.task u w.tuning n := by
  obtain ⟨n,h₁,h₂,hh⟩ := o.switch_class (hu.mono (admitted hk).le) hs
  exact ⟨n,h₁.trans (o.mean_lt hk hu true).symm,h₂.trans (o.mean_eq hk hu true).symm,hh⟩

end Oriented

end Settings

end Datum
end HeatSelection.Switch
