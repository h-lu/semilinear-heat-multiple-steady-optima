module

public import HeatProof.PositiveOrder

/-!
# A one-sided estimate from the free end independent of the entrance velocity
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


theorem Frame.exit_clock {h : P.Prepared w} (i : h.Frame T X) (j : h.Frame T Y)
    (hf : h.Faster T X Y position 0)
    (hm : h.MarginAt T X Y position (P.finish w T) c B)
    (ht : t ∈ P.zone w T) (hh : P.L ≤ t-B) (hb : 0 ≤ B) :
    (h.phase T X t).1-(h.phase T Y t).1 ≤ ‖position‖*B := by
  unfold Faster at hf
  rw [add_zero,sub_zero] at hf
  have ho := i.leg.order h.flat position j.leg (show Icc P.L (P.finish w T) ⊆
    P.zone w T from Subset.rfl) hf
  refine ho.upper hh ht.2 hb hm.1 ?_
  intro r hr
  apply hm.2 _ ⟨by linarith only [hh,ht.2,hr.1],hr.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
  linarith only [hr.1]

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem exit_bound (j : h.Runs F W)
    (hf : ∀ᶠ n in atTop, 0 < h.value (F n) (W n) ∧
      h.value (F n) (W n) < h.value (F n) (Z n))
    (he : ∀ᶠ n in atTop, ‖h.right (F n) (Z n)-h.right (F n) (W n)‖ ≤
      exitFactor P*h.gap (F n) (Z n) (W n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ P.zone w (F n), P.L+1 ≤ t →
      (h.phase (F n) (Z n) t).1-(h.phase (F n) (W n) t).1 ≤ C*h.gap (F n) (Z n) (W n) := by
  let c := position (h.h.dynamics h.goal)/4
  have hp := h.goal_up
  have hc : 0 < c := by unfold c;positivity
  let M := ‖position‖*exitFactor P
  have hj := exitFactor_pos P
  have hm : 0 ≤ M := by unfold M;positivity
  let B := (M+1)/c
  have hb : 0 < B := by unfold B;positivity
  have hd : M < c*B := by unfold B;rw [mul_div_cancel₀ _ hc.ne'];linarith
  have hl := i.margin_after (p := position) (a := fun n => P.finish w (F n)) j
    (Eventually.of_forall fun n => (i.frame n).stop) i.right_lim
    (he.mono fun n hh => by
      rw [← map_sub]
      exact (position.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg position)).trans
        (mul_assoc ..).symm.le))
    (hf.mono fun n hn => hn.2.ne') hc hd (by unfold c;linarith only [hp])
  have hr := (i.gap_lim j).const_mul B
  rw [mul_zero] at hr
  refine ⟨‖position‖*B,by positivity,?_⟩
  filter_upwards [hf,hl,hr.eventually_le_const zero_lt_one] with n hn hh hu t ht hs
  rw [mul_assoc]
  exact (i.frame n).exit_clock (j.frame n) ((i.frame n).faster (j.frame n) hn.1 hn.2)
    hh ht (by linarith only [hs,hu]) (mul_nonneg hb.le (abs_nonneg _))

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
