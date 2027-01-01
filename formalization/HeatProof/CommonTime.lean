module

public import HeatProof.ArmPair

/-!
# Proportional remote errors for variations with a common horizon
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

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}

namespace Strip
variable {h} (i : h.Strip τ L U X)
include i


variable {θ : ℝ}

theorem aligned (j : h.Strip τ L U Y) (u : h.Rates τ θ)
    (hr : ∀ t ∈ uIcc 0 s, r+t ∈ Icc L U ∧ clearance L U (r+t) = |t|)
    (hm : ∀ t ∈ Icc L U, ‖X t-Y t‖ ≤ M) :
    h.Together τ θ s (fun t => X (r+t)) (fun t => Y (r+t))
      (h.spine X L U r) (h.spine Y L U r) (farScale τ θ s (diffFactor d δ a τ w b*M)) := by
  refine ⟨i.arm hr,j.arm hr,u,?_⟩
  rw [far_cancel,shadow,shadow,i.leg.flow,j.leg.flow,← (hr s right_mem_uIcc).2]
  exact i.difference j hm (hr s right_mem_uIcc).1

theorem aligned_left (j : h.Strip τ L U Y) (u : h.Rates τ θ) (hs : 0 ≤ s)
    (hl : 2*s ≤ U-L) (hm : ∀ t ∈ Icc L U, ‖X t-Y t‖ ≤ M) :
    h.Together τ θ s (fun t => X (L+t)) (fun t => Y (L+t))
      (h.spine X L U L) (h.spine Y L U L) (farScale τ θ s (diffFactor d δ a τ w b*M)) := by
  apply i.aligned j u _ hm
  rw [uIcc_of_le hs]
  intro t ht
  refine ⟨⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2,hl,hs]⟩,?_⟩
  rw [clearance,add_sub_cancel_left,abs_of_nonneg ht.1,min_eq_left (by linarith only [ht.2,hl])]

theorem aligned_right (j : h.Strip τ L U Y) (u : h.Rates τ θ) (hs : 0 ≤ s)
    (hl : 2*s ≤ U-L) (hm : ∀ t ∈ Icc L U, ‖X t-Y t‖ ≤ M) :
    h.Together τ θ (-s) (fun t => X (U+t)) (fun t => Y (U+t))
      (h.spine X L U U) (h.spine Y L U U) (farScale τ θ s (diffFactor d δ a τ w b*M)) := by
  rw [show farScale τ θ s (diffFactor d δ a τ w b*M) =
    farScale τ θ (-s) (diffFactor d δ a τ w b*M) by rw [farScale,farScale,abs_neg]]
  apply i.aligned j u _ hm
  rw [uIcc_of_ge (neg_nonpos.mpr hs)]
  intro t ht
  refine ⟨⟨by linarith only [ht.1,hl,hs],add_le_of_nonpos_right ht.2⟩,?_⟩
  rw [clearance,abs_of_nonpos ht.2,min_eq_right (by linarith only [ht.1,hl])]
  ring

end Strip

end Datum.Bounds.Patch
end HeatSelection.Switch
