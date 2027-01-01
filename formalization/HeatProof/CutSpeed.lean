module

public import HeatProof.CutFrame

/-!
# Conserved energy and transversality outside the inner box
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


theorem leg : h.h.Leg (P.zone w T) (h.phase T X) := i.strip.leg

theorem start : P.L ∈ P.zone w T := left_mem_Icc.mpr i.strip.ordered

theorem stop : P.finish w T ∈ P.zone w T := right_mem_Icc.mpr i.strip.ordered

theorem conserve (ht : t ∈ P.zone w T) :
    h.h.energy (h.phase T X t) = h.value T X := i.leg.conserve ht i.start

theorem right_value : h.h.energy (h.right T X) = h.value T X := i.conserve i.stop

theorem left_inside : ‖h.left T X‖ ≤ h.h.extent := i.strip.inside i.start
theorem right_inside : ‖h.right T X‖ ≤ h.h.extent := i.strip.inside i.stop

theorem left_room :
    ‖h.left T X‖+innerSize P.b P.d P.δ P.a P.τ ≤ h.h.extent := i.strip.room i.start

theorem right_room :
    ‖h.right T X‖+innerSize P.b P.d P.δ P.a P.τ ≤ h.h.extent := i.strip.room i.stop

theorem right_pos : 0 < (h.right T X).1 := P.opos.trans_le i.loc.1

theorem right_vel : 0 < (h.right T X).2 :=
  lt_of_lt_of_le (div_pos (sq_pos_of_pos P.opos) (mul_pos two_pos (ratio_pos P.m))) i.loc.2

theorem lower : -hurdle P.m P.B ≤ h.value T X :=
  (abs_le.mp (i.small.trans (min_le_left _ _))).1

theorem cap : |h.value T X| ≤ P.f :=
  i.small.trans ((min_le_right _ _).trans (min_le_left _ _))

theorem right_speed : 2*P.speed ≤ |(h.h.dynamics (h.right T X)).1| := by
  rw [speed,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h.flat.outer_speed i.right_inside P.bpos h.size
    (P.below.trans (i.loc.1.trans (le_abs_self _))) (i.right_value.symm ▸ i.lower)

theorem left_speed (hr : P.R/2 < ‖h.left T X‖) :
    2*P.speed ≤ |(h.h.dynamics (h.left T X)).1| := by
  rw [speed,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply h.flat.outer_speed i.left_inside P.bpos h.size _ i.lower
  by_contra! hq
  exact hr.not_ge (h.flat.quiet i.left_inside (half_pos P.rpos) (hq.le.trans P.inner)
    ((le_abs_self (h.value T X)).trans (i.small.trans ((min_le_right _ _).trans
      (min_le_right _ _)))))

theorem cross (hs : (h.left T X).1 ≤ 0) :
    0 < h.value T X ∧ 0 < (h.left T X).2 := by
  have he := i.leg.crossing h.flat i.start i.stop false hs i.right_pos
  exact ⟨he,i.leg.vel_pos h.flat i.stop (i.right_value.symm ▸ he) i.right_vel i.start⟩

end Frame

end Prepared

end Settings

end Datum
end HeatSelection.Switch
