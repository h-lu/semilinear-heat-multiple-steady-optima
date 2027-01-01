module

public import HeatProof.MiddleThird

/-!
# Sign of the time support in the shifted Hamiltonian variables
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
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}


def excess (x : H g) (T : ℝ) := value w.task T x-HeatSelection.m w.task*T

theorem shift_support {a b : H g} {v : U g} {W : E g}
    (hd : w.params.Dynamics (a,w.terminal-b) W)
    (hv : v = -cut (du_le_dx D.hg) b) :
    running w.task a v+⟪b,W.1⟫_ℝ-HeatSelection.m w.task =
      -w.params.hamilton (a,w.terminal-b) W := by
  have hi := w.input_eq hv
  have he : Drift w.task a (inject D.hg v-W.1) := by
    rw [← hi]
    apply drift_iff.mpr
    rw [sub_sub_eq_add_sub]
    exact hd.left
  have hh : running w.task a v-running w.task 0 0 =
      psi D.test w.β w.l a v-⟪w.terminal,W.1⟫_ℝ := shift D.test w.model w.ep he
  change _ - HeatSelection.m (D.task w.ε w.β) = _
  rw [w.range.minimum,Params.hamilton,inner_sub_left,hi]
  change _ + _ - running w.task 0 0 = _
  change _ = -(_-psi D.test w.β w.l a v)
  linarith only [hh]

variable {w} {M K : ℝ} (i : SpeedBudget w.model T x u y p R M)
include i

theorem budget_best (hk : 0 ≤ K) (hx : BoundedBy x K) : w.Best K T (w.optPath y p) := by
  refine ⟨shot_of_system i.toSystem i.size hk hx,u,?_,i.input.mono (fun _ h => w.input_eq h)⟩
  change Optimal w.task T (y 0) u y
  rw [i.state.2.2.2.1]
  exact i.optimal

theorem support_at {W : E g} (hs : s ∈ Ioo 0 T)
    (hd : w.params.Dynamics (w.optPath y p s) W) (hy : HasDerivAt y W.1 s)
    (hc : HasDerivAt (fun t => cost w.task t u y) (running w.task (y s) (u s)) s)
    (hu : u s = -cut (du_le_dx D.hg) (p s)) :
    UpperTouch (w.excess x) T (-w.params.hamilton (w.optPath y p s) W) := by
  rw [optPath,← w.shift_support hd hu]
  exact (i.time_support i.optimal i.size hs hy hc).subtract _

end Datum.Well
end HeatSelection.Switch
