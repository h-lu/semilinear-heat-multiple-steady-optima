module

public import HeatProof.PairRatio

/-!
# Ground state of the actuator potential and its gap
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def inside (hg : Allowed g) : Op g :=
  (inject hg).toContinuousLinearMap.comp (cut (du_le_dx hg))

theorem inside_ae (hg : Allowed g) :
    ActsAs (inside hg) ((actuator g).indicator (fun _ => 1)) := by
  intro x
  filter_upwards [Datum.actuator_field hg x] with ξ he
  change inject hg (cut (du_le_dx hg) x) ξ = _
  rw [he]
  by_cases h : ξ ∈ actuator g
  · rw [indicator_of_mem h,indicator_of_mem h,one_mul]
  rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]

theorem inside_le (hg : Allowed g) (x : H g) : ‖inside hg x‖ ≤ ‖x‖ :=
  ((inject hg).norm_map _).le.trans (cut_norm (du_le_dx hg) x)

theorem inside_inner (hg : Allowed g) (x : H g) :
    ⟪x,inside hg x⟫_ℝ = ‖cut (du_le_dx hg) x‖^2 := by
  change ⟪x,inject hg (cut _ x)⟫_ℝ = _
  rw [real_inner_comm,inject_inner,real_inner_self_eq_norm_sq]

namespace Datum.Bounds
variable {D : Datum g} (b : Bounds D)

def potential := (inside D.hg).comp b.refPair.Q

theorem ground : Picone.Ground D.Y b.potential b.c := by
  refine ⟨b.pos,b.refPair.floor,fun h => D.P_ne ?_,?_,?_⟩
  · exact b.refPair.apply.symm.trans ((congrArg b.refPair.Q h).trans (map_zero _))
  · rw [potential,ContinuousLinearMap.comp_apply,b.refPair.apply]
    change Dirichlet D.Y (D.Y - inject D.hg (cut _ D.P))
    rw [D.P_control]
    exact D.Y_graph
  refine ⟨(actuator g).indicator (fun ξ => D.P ξ/D.Y ξ),fun x => ?_,?_⟩
  · filter_upwards [inside_ae D.hg (b.refPair.Q x),b.refPair.action x] with ξ hi he
    rw [potential,ContinuousLinearMap.comp_apply,hi,he]
    by_cases h : ξ ∈ actuator g
    · rw [indicator_of_mem h,indicator_of_mem h,one_mul]
    rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul,zero_mul]
  filter_upwards [b.refPair.quotient] with ξ hi
  by_cases h : ξ ∈ actuator g
  · rw [indicator_of_mem h]
    exact b.low_pos.le.trans hi.1
  rw [indicator_of_notMem h]

def gap := (b.ground.transverse D.hg).choose

theorem gap_pos : 0 < b.gap := (b.ground.transverse D.hg).choose_spec.1

theorem control {x y : H g} (hd : Dirichlet x y) :
    b.gap*‖x‖^2 ≤ (⟪x,x-y⟫_ℝ - ⟪x,b.potential x⟫_ℝ) + ⟪x,D.Y⟫_ℝ^2 :=
  (b.ground.transverse D.hg).choose_spec.2 x y hd

end Datum.Bounds
end HeatSelection.Switch
