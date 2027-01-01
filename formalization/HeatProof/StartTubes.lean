module

public import HeatProof.CommonStart

/-!
# Physical heat equations for the compared shots and their central lifts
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


open Params

theorem Frame.tube {h : P.Prepared w} (i : h.Frame T X) (ht : s ≤ P.span w T) :
    w.params.Tube (P.ballSize w) (P.L+s) X := by
  have he : Icc 0 (P.L+s) ⊆ Icc 0 T := Icc_subset_Icc_right (i.near ht)
  exact ⟨i.best.motion.mono he,fun r hr =>
    (i.best.toShot.scaled h.slim (he hr)).mono (le_max_right _ _)⟩

theorem Frame.tube_long {h : P.Prepared w} (i : h.Frame T X) (ht : s+1 ≤ P.span w T) :
    w.params.Tube (P.ballSize w) (P.L+s+1) X := by
  rw [add_assoc]
  exact i.tube ht

theorem Frame.shadow_tube {h : P.Prepared w} (i : h.Frame T X) (ht : s ≤ P.span w T) :
    w.params.Tube 1 s (h.h.shadow (h.left T X)) := by
  have ha := (i.entry i i.span_nn (le_min le_rfl le_rfl)).pair.first
  have hb : ∀ r ∈ Icc 0 s, PairBound (h.h.shadow (h.left T X) r) P.a := by
    intro r hr
    exact h.h.restore_bound (ha.central.inside r (by
      rw [uIcc_of_le i.span_nn]
      exact Icc_subset_Icc_right ht hr))
  refine ⟨w.params.motion_iff.mpr ?_, fun r hr => (hb r hr).mono h.h.fit.unit⟩
  exact Arc.congr (h.h.shadow_arc _ _) (fun _ _ => rfl)
    (fun r hr => (h.h.fit.toValid.agree (hb r hr)).symm)

namespace CommonStart
variable {h} (i : h.CommonStart T X U Y)
include i

theorem start : ‖X (P.L+0)-Y (P.L+0)‖ ≤ P.cutGain*(h.left T X).2 := by
  rw [add_zero]
  exact i.bound.1 _ (right_mem_Icc.mpr P.lpos.le)

theorem far : P.remote (P.span w T) ≤ P.cutGain*(h.left T X).2 :=
  i.remote.trans (le_mul_of_one_le_left i.positive.le P.cutGain_large)

theorem estimate (hr : r ∈ Icc 0 (P.span w T)) :
    ‖X (P.L+r)-Y (P.L+r)-(h.h.shadow (h.left T X) r-h.h.shadow (h.left U Y) r)‖ ≤
      P.armGain*(P.cutGain*(h.left T X).2)*Real.exp (-P.θ*r) := by
  have he := i.entry.pair.estimate i.start i.bound.2 i.far (t := r)
    (by rw [uIcc_of_le i.one.span_nn];exact hr)
  rw [abs_of_nonneg hr.1] at he
  exact he

end CommonStart

end Prepared

end Settings

end Datum
end HeatSelection.Switch
