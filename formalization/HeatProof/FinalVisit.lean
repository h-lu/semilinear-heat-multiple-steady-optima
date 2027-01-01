module

public import HeatProof.DestinationPrice

/-!
# Visits to the zero well with arbitrarily much time still to run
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


include h

theorem final_visit (hs : 0 ≤ s) (hc : 0 < c) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X →
      ∃ t ∈ Icc 0 T, s ≤ T-t ∧ ‖(X t).1‖ < c := by
  have hh := (error_lim P tendsto_abs_atBot_atTop).add h.shadow_out.norm
  rw [show w.point false = 0 from rfl,norm_zero,add_zero] at hh
  obtain ⟨r,hr,he⟩ := ((eventually_le_atBot (-s)).and (hh.eventually_lt_const hc)).exists
  have hr' := hr.trans (neg_nonpos.mpr hs)
  have hb := h.ending (A := {x | error P r + ‖h.h.shadow x r‖ < c})
    (((h.h.shadow_data r).norm.continuousAt.const_add (error P r)).tendsto
      (gt_mem_nhds he))
  filter_upwards [P.long w (2*(-r)),hb] with T ht hm X i
  have hf : P.finish w T ≤ T := P.before
  refine ⟨P.finish w T+r,⟨by linarith only [ht,hr',P.lpos],by linarith only [hf,hr']⟩,
    by linarith only [hf,hr],?_⟩
  have hi := i.strip.right (neg_nonneg.mpr hr') (by linarith only [ht])
  rw [neg_neg] at hi
  have hx : ‖X (P.finish w T+r)-h.h.shadow (h.right T X) r‖ ≤ error P r :=
    hi.close r right_mem_uIcc
  exact (norm_fst_le _).trans_lt ((norm_le_norm_sub_add _ _).trans_lt
    ((add_le_add hx le_rfl).trans_lt (hm _ i)))

end Prepared

end Settings

end Datum
end HeatSelection.Switch
