module

public import HeatProof.DensityRanges

/-!
# Choosing uniform margins before the small parameter limit
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}


open Fits

structure Margin (b : Bounds D) where
  α : ℝ
  δ : ℝ
  a_pos : 0 < α
  a_small : α ≤ 1
  d_pos : 0 < δ
  local_size : δ*size g ≤ 1
  local_error : ceilingN D*(δ*size g) < α
  near : 0 < 1/36*D.quarticCoeff-3*α*(size g)^2*(size g)^2
  small : 2*α < lateral b
  large : α*ceilingN D < lateral b

theorem margin (b : Bounds D) : Nonempty (Margin b) := by
  have hf := D.quartic_pos
  have hl := lateral_pos b
  have h₁ : Continuous (fun a : ℝ => 1/36*D.quarticCoeff-3*a*(size g)^2*(size g)^2) := by fun_prop
  have h₂ : Continuous (fun a : ℝ => 2*a) := by fun_prop
  have h₃ : Continuous (fun a : ℝ => a*ceilingN D) := by fun_prop
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1 ∧
      0 < 1/36*D.quarticCoeff-3*a*(size g)^2*(size g)^2 ∧
      2*a < lateral b ∧ a*ceilingN D < lateral b := by
    exact (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (zero_lt_one : (0:ℝ)<1))).and
        (((h₁.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
          (lt_mem_nhds (by simp; positivity))).and
          (((h₂.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
            (gt_mem_nhds (by simpa using hl))).and
            ((h₃.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
              (gt_mem_nhds (by simpa using hl))))))
  obtain ⟨α,ha,ha',hn,hs,hb⟩ := he.exists
  have h₄ : Continuous (fun d : ℝ => d*size g) := by fun_prop
  have h₅ : Continuous (fun d : ℝ => ceilingN D*(d*size g)) := by fun_prop
  have hd : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d*size g ≤ 1 ∧ ceilingN D*(d*size g) < α := by
    exact (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and (((h₄.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (ge_mem_nhds (by simp))).and ((h₅.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (gt_mem_nhds (by simpa using ha))))
  obtain ⟨δ,hδ,hm,hc⟩ := hd.exists
  exact ⟨⟨α,δ,ha,ha',hδ,hm,hc,hn,hs,hb⟩⟩

end Datum.Bounds
end HeatSelection.Switch
