module

public import HeatProof.ShearBound

/-!
# A positive position difference forced by an initial velocity difference
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

theorem shear_push (x y : Spectral.Phase) {H V : ℝ} (hh : 1 ≤ H) (hv : 0 < V)
    (hd : V = x.2-y.2)
    (hq : V-H*(V/2) ≤ x.1-y.1)
    (he : ∀ t ∈ Icc 0 H, ‖h.dynamics (h.flight x t)-h.dynamics (h.flight y t)-nilpotent (h.flight x t-h.flight y t)‖ ≤
      V/4/H) : V ≤ (h.flight x H).1-(h.flight y H).1 := by
  have vv (x : Spectral.Phase) (t : ℝ) : HasDerivAt (fun r => (h.flight x r).2)
      (h.dynamics (h.flight x t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h.flight_deriv x t)
  have qq (x : Spectral.Phase) (t : ℝ) : HasDerivAt (fun r => (h.flight x r).1)
      (h.dynamics (h.flight x t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h.flight_deriv x t)
  have hp := one_pos.trans_le hh
  have hb (t : ℝ) (ht : t ∈ Icc 0 H) :
      3*V/4 ≤ (h.flight x t).2-(h.flight y t).2 := by
    have hh := advance (f := fun t => (h.flight x t).2-(h.flight y t).2)
      (f' := fun t => (h.dynamics (h.flight x t)).2-(h.dynamics (h.flight y t)).2)
      (c := -(V/4/H)) ht.1 (fun r _ => (vv x r).sub (vv y r))
    have ha : ∀ r ∈ Icc 0 t, -(V/4/H) ≤ (h.dynamics (h.flight x r)).2-(h.dynamics (h.flight y r)).2 := by
      intro r hr
      have hj := (norm_snd_le _).trans (he _ (Icc_subset_Icc_right ht.2 hr))
      simp only [Prod.snd_sub,phase_nil,sub_zero,Real.norm_eq_abs] at hj
      exact (abs_le.mp hj).1
    have hu := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ V/4/H)
    rw [div_mul_cancel₀ _ hp.ne'] at hu
    specialize hh ha
    rw [flight_zero,flight_zero] at hh
    linarith only [hh,hd,hu]
  have hx (t : ℝ) (ht : t ∈ Icc 0 H) :
      V/2 ≤ (h.dynamics (h.flight x t)).1-(h.dynamics (h.flight y t)).1 := by
    have hj := (norm_fst_le _).trans (he t ht)
    simp only [Prod.fst_sub,phase_nil,Prod.snd_sub,Real.norm_eq_abs] at hj
    linarith only [abs_le.mp hj,hb t ht,div_le_self (by positivity : 0 ≤ V/4) hh]
  have hz := advance hp.le (fun r _ => (qq x r).sub (qq y r)) hx
  simp only [Pi.sub_apply,flight_zero] at hz
  linarith only [hz,hq]


end Datum.Bounds.Patch
end HeatSelection.Switch
