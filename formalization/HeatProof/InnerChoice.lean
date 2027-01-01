module

public import HeatProof.InnerAcceleration

/-!
# An arbitrarily small acceleration coefficient on a uniform inner box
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

variable {η c A B R ξ : ℝ}


theorem inner_small (m : Margin b) (d : Decay D) (hδ : 0 < δ) (ht : 2*δ ≤ d.k)
    (ha : 0 < a) (hx : 0 < ξ) (hc : 0 < c) :
    ∃ R ∈ Ioc (0:ℝ) c, ForSmall (D := D) (fun w => ∀ h : Patch m w d a δ, h.Inner R ξ) := by
  have hk := (D.K_lim.const_mul (3*b.extent^2)).const_mul (6*‖coords D‖)
  rw [mul_zero,mul_zero] at hk
  have hi := (fitted_lim d hδ ht).and (((perturbation_lim d δ).eventually_le_const hx).and
    (hk.eventually_le_const hx))
  obtain ⟨A,⟨hA,hu⟩,hf⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ha)).and (nest.mp hi)).exists
  have hp : 0 < widthFactor b d δ := by linarith only [width_large b d δ]
  let R := min (A/widthFactor b d δ) c
  have hR : 0 < R := lt_min (div_pos hA hp) hc
  have hr : widthFactor b d δ*R ≤ A := (le_div_iff₀' hp).mp (min_le_left _ _)
  have hd : ForSmall (D := D) (fun w => w.d ≤ R) :=
    forSmall fun _ h => h.scale.eventually_le_const hR
  obtain ⟨e,he,hh⟩ := hf.and hd
  refine ⟨R,⟨hR,min_le_right _ _⟩,e,he,?_⟩
  intro w hw h
  obtain ⟨⟨hp',hl,hk'⟩,hd'⟩ := hh w hw
  exact h.inner_of_cut hp' hu hR hr hd' hx hl hk'

end Datum.Bounds.Patch
end HeatSelection.Switch
