module

public import HeatProof.OneSidedClock

/-!
# Uniform approximation by shear for differences near the small wells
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


structure Shear (h : Patch m w d a δ) (e : ℝ) : Prop where
  near : ∀ i : Bool, ∃ r : ℝ, 0 < r ∧ ∀ x y : Spectral.Phase,
    ‖x-(w.location i,0)‖ ≤ r → ‖y-(w.location i,0)‖ ≤ r →
      ‖h.dynamics x-h.dynamics y-nilpotent (x-y)‖ ≤ e*‖x-y‖

theorem shear_small (m : Margin b) (d : Decay D) (δ : ℝ) (ha : 0 < a) {e : ℝ} (he : 0 < e) :
    ForSmall (D := D) (fun w => ∀ h : Patch m w d a δ, h.Shear e) := by
  have hi := (perturbation_lim d δ).eventually_le_const he
  obtain ⟨A,⟨hA,hu⟩,hf⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ha)).and (nest.mp hi)).exists
  have hp : 0 < widthFactor b d δ := by linarith only [width_large b d δ]
  let R := A/widthFactor b d δ/2
  have hR : 0 < R := by unfold R;positivity
  have hd : ForSmall (D := D) (fun w => w.d ≤ R) :=
    forSmall fun _ h => h.scale.eventually_le_const hR
  obtain ⟨c,hc,hm⟩ := hf.and hd
  refine ⟨c,hc,?_⟩
  intro w hw h
  obtain ⟨hl,hd'⟩ := hm w hw
  constructor
  intro i
  have hb : ‖(w.location i,(0:ℝ))‖ ≤ R := by
    apply max_le _ (by rw [norm_zero];exact hR.le)
    cases i
    · exact (norm_zero (E := ℝ)).trans_le hR.le
    change ‖-w.d‖ ≤ R
    rwa [Real.norm_eq_abs,abs_neg,abs_of_pos w.d_pos]
  have hj (x : Spectral.Phase) (hx : ‖x-(w.location i,0)‖ ≤ R) : PairBound (h.restore x) A := by
    apply h.inner_bound
    rw [← le_div_iff₀' hp]
    change ‖x‖ ≤ _
    linarith only [norm_le_norm_sub_add x (w.location i,0),hx,hb,
      show 2*R = A/widthFactor b d δ by unfold R; ring]
  exact ⟨R,hR,fun x y hx hy => (h.inner_error hA.le hu (hj x hx) (hj y hy)).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

end Datum.Bounds.Patch
end HeatSelection.Switch
