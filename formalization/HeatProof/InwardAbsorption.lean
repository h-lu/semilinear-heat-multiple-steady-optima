module

public import HeatProof.RemoteVariation

/-!
# Exponential control towards an endpoint with the central component prescribed there
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral
variable {V : Mat g} {S : Set ℝ} {X f : ℝ → E g} {s t a b r T R M : ℝ}


open Datum
variable {D : Datum g} {d : Decay D} {L θ : ℝ}

theorem inward_distance (hr : r ∈ uIcc a s) : |r-a|+|r-s| = |s-a| := by
  rcases le_total a s with h|h
  · rw [uIcc_of_le h] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1),abs_of_nonpos (sub_nonpos.mpr hr.2),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [uIcc_of_ge h] at hr
  rw [abs_of_nonpos (sub_nonpos.mpr hr.2),abs_of_nonneg (sub_nonneg.mpr hr.1),
    abs_of_nonpos (sub_nonpos.mpr h)]
  ring

theorem inward_scale (θ R : ℝ) (hr : r ∈ uIcc a s) :
    R*Real.exp (-θ*|s-a|)*Real.exp (θ*|r-s|) = R*Real.exp (-θ*|r-a|) := by
  rw [mul_assoc,← Real.exp_add,← inward_distance hr]
  ring_nf

theorem Decay.inward (hθ : 0 < θ) (hz : θ ≤ d.k)
    (h : Arc D.ref S X f) (hi : uIcc a s ⊆ S)
    (hL : 0 ≤ L) (hk : d.localCoeff θ*L ≤ 1/2)
    (hc : ‖coords D (X s)‖ ≤ R*Real.exp (-θ*|s-a|))
    (ha : ‖D.fast (X a)‖ ≤ R)
    (hs : ‖D.fast (X s)‖ ≤ R*Real.exp (-θ*|s-a|))
    (hf : ∀ r ∈ uIcc a s, ‖f r‖ ≤ L*‖X r‖+R*Real.exp (-θ*|r-a|))
    (r : ℝ) (hr : r ∈ uIcc a s) :
    ‖X r‖ ≤ 2*d.localCoeff θ*R*Real.exp (-θ*|r-a|) := by
  have he (t) (ht : t=a ∨ t=s) :
      ‖D.fast (X t)‖ ≤ L*‖X t‖+R*Real.exp (-θ*|s-a|)*Real.exp (θ*|t-s|) := by
    apply le_add_of_nonneg_of_le (mul_nonneg hL (norm_nonneg _))
    rcases ht with rfl|rfl
    · rw [inward_scale θ R left_mem_uIcc,sub_self,abs_zero,mul_zero,Real.exp_zero,mul_one]
      exact ha
    rw [sub_self,abs_zero,mul_zero,Real.exp_zero,mul_one]
    exact hs
  have hh := d.finite_absorb hθ hz h hi right_mem_uIcc hL hk hc
    (he _ (min_choice _ _)) (he _ (max_choice _ _)) (fun t ht => by
      rw [inward_scale θ R ht]; exact hf _ ht) r hr
  rwa [mul_assoc (2*d.localCoeff θ),inward_scale θ R hr,← mul_assoc] at hh

end Spectral
end HeatSelection.Switch
