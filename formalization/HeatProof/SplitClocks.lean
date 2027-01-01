module

public import HeatProof.ClockBalance

/-!
# The two time readings at a common crossing level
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

namespace Split
variable {h} (i : h.Split T X s)
include i


theorem left_clock :
    ClockBound P.L s (w.rate true) (h.h.passConstant true (w.d/2))
      (h.h.passWeight true*h.value T X) ((h.left T X).1+w.d) (w.d/2) := by
  have ht : Icc P.L s ⊆ P.zone w T := Icc_subset_Icc le_rfl i.zone.2
  have hs := i.frame.leg.pass_clock h.flat true (half_pos w.d_pos) i.positive i.zone.1 ht
    (fun r hr => ⟨i.frame.conserve (ht hr),i.frame.rising i.positive (ht hr),
      i.first _ (ht hr) ⟨P.lpos.le.trans hr.1,hr.2⟩⟩)
  rw [i.half,show w.location true = -w.d from rfl,sub_neg_eq_add,
    show -w.d/2- -w.d = w.d/2 by ring] at hs
  exact hs

theorem right_clock :
    ClockBound s (P.finish w T) (w.rate false) (h.h.passConstant false (w.d/2))
      (h.h.passWeight false*h.value T X) (-w.d/2) (h.right T X).1 := by
  have ht : Icc s (P.finish w T) ⊆ P.zone w T := Icc_subset_Icc i.zone.1 le_rfl
  have hs := i.frame.leg.pass_clock h.flat false (half_pos w.d_pos) i.positive i.zone.2 ht
    (fun r hr => ⟨i.frame.conserve (ht hr),i.frame.rising i.positive (ht hr),
      i.second _ (ht hr) ⟨hr.1,hr.2.trans P.before⟩⟩)
  rw [i.half,show w.location false = 0 from rfl,sub_zero,sub_zero] at hs
  exact hs

theorem first_short : w.d/2-((h.left T X).1+w.d) ≤ 1 := by
  have hh : |(h.left T X).1| ≤ h.h.extent := (norm_fst_le _).trans i.frame.left_inside
  linarith only [abs_le.mp hh,h.h.extent_lt,w.d_pos]

theorem last_short : (h.right T X).1- -w.d/2 ≤ 1 := by
  have hh : |(h.right T X).1| ≤ h.h.extent := (norm_fst_le _).trans i.frame.right_inside
  linarith only [abs_le.mp hh,h.h.extent_lt,h.h.scale]

end Split

end Prepared

end Settings

end Datum
end HeatSelection.Switch
