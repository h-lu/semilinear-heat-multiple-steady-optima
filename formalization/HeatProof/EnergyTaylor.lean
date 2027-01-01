module

public import HeatProof.EnergyForm

/-!
# Cubic remainder of the energy at each stationary position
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

namespace Flat
variable {h} {η : ℝ} (u : h.Flat η)
include u


theorem energy_taylor (i : Bool) (hx : ‖x‖ ≤ h.extent) :
    |h.energy x-h.density (saddle w i)*wedge (h.matrix i (x-saddle w i)) (x-saddle w i)/2| ≤
      h.formError*‖x-saddle w i‖^3 := by
  let z := saddle w i
  let y := x-z
  let f (t : ℝ) := z+t • y
  let c := h.density z*wedge (h.matrix i y) y
  have hz : ‖z‖ ≤ h.extent := (h.incoming_well i).inside
  have hi (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖f s‖ ≤ h.extent := by
    have hj := convex_closedBall (0:Spectral.Phase) h.extent (mem_closedBall_zero_iff.mpr hz)
      (mem_closedBall_zero_iff.mpr hx) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
    rw [show f s = (1-s) • z+s • x by unfold f y;module]
    exact mem_closedBall_zero_iff.mp hj
  let F (s : ℝ) := h.energy (f s)-s^2*c/2
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (h.grad (f s) y-s*c) s := by
    have hh : HasDerivAt f y s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const y).const_add z
    have hj := (((hasDerivAt_id' s).pow 2).mul_const c).div_const 2
    have hk : HasDerivAt (fun t : ℝ => t^2*c/2) (s*c) s := by
      convert hj using 1
      norm_num
      ring
    exact ((h.energy_deriv (hi s hs)).comp_hasDerivAt _ hh).sub hk
  have hh : ContinuousOn F (Icc 0 1) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hh
    (fun r hr => hd _ (Ioo_subset_Icc_self hr))
  have hl : F 0 = 0 := by
    simp only [F,f,zero_smul,add_zero,show h.energy z = 0 from h.well_energy i]
    norm_num
  have hk : F 1 = h.energy x-c/2 := by
    simp only [F,f,y,one_smul,add_sub_cancel,one_pow,one_mul]
  rw [hk,hl,sub_zero,sub_zero,div_one] at he
  change |h.energy x-c/2| ≤ _
  rw [← he]
  exact u.along_line i y (Ioo_subset_Icc_self hs)

end Flat

end Datum.Bounds.Patch
end HeatSelection.Switch
