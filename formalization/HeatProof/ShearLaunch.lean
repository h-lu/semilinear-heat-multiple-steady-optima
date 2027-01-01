module

public import HeatProof.ShearScale

/-!
# Conversion of the fast entrance bound into a position lead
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


theorem launch_time (hs : h.h.Shear P.tolerance) (b : Bool) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : Spectral.Phase,
      ‖x-(w.location b,0)‖ ≤ r → ‖y-(w.location b,0)‖ ≤ r →
      y.2 < x.2 → ‖x-y‖ ≤ P.startFactor*|x.2-y.2| →
      x.2-y.2 ≤ (h.h.flight x P.delay).1-(h.h.flight y P.delay).1 := by
  obtain ⟨R,hR,he⟩ := hs.near b
  let r := R/P.amplifier
  have hp := P.amplifier_pos
  have hq := P.startFactor_pos
  refine ⟨r,div_pos hR hp,?_⟩
  intro x y hx hy hv hh
  have hm (x : Spectral.Phase) (hx : ‖x-(w.location b,0)‖ ≤ r)
      (t : ℝ) (ht : t ∈ Icc 0 P.delay) : ‖h.h.flight x t-(w.location b,0)‖ ≤ R := by
    have hz := h.delayed x (w.location b,0) ht
    rw [flight_fixed] at hz
    exact hz.trans ((le_div_iff₀' hp).mp hx)
  rw [abs_of_pos (sub_pos.mpr hv)] at hh
  apply h.h.shear_push x y P.delay_large (sub_pos.mpr hv) rfl
  · rw [delay]
    have ha : |x.1-y.1| ≤ _ := (norm_fst_le _).trans hh
    linarith only [abs_le.mp ha]
  intro t ht
  have ha := (h.delayed x y ht).trans (mul_le_mul_of_nonneg_left hh hp.le)
  refine (he _ _ (hm x hx _ ht) (hm y hy _ ht)).trans
    ((mul_le_mul_of_nonneg_left ha P.tolerance_pos.le).trans_eq ?_)
  unfold tolerance
  rw [← mul_assoc P.amplifier,← mul_assoc,div_mul_cancel₀ _ (mul_pos hp hq).ne']
  ring

end Prepared

end Settings

end Datum
end HeatSelection.Switch
