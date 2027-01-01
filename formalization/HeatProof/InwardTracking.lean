module

public import HeatProof.InwardForce

/-!
# Simultaneous one-sided tracking from either cut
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
variable {D : Datum g} {d : Decay D} {L δ θ τ A : ℝ}

namespace Sheet.Jet
variable {P : Sheet d δ L} (j : P.Jet A) {Y U V' : ℝ → E g}
include j


theorem inward (ht : P.Tracks θ) (hr : δ+θ ≤ τ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (h : P.Orbit (uIcc a s) X) (k : P.Orbit (uIcc a s) Y)
    (hu : P.Orbit (uIcc a s) U) (hv : P.Orbit (uIcc a s) V')
    (ha : ‖X a-Y a-(U a-V' a)‖ ≤ R)
    (hs : ‖X s-Y s-(U s-V' s)‖ ≤ R*Real.exp (-θ*|s-a|))
    (hb : ∀ r ∈ uIcc a s, PairBound (U r-V' r) (R*Real.exp (δ*|r-a|)))
    (hj : ∀ r ∈ uIcc a s, ‖Y r-V' r‖ ≤ M*Real.exp (-τ*|r-a|))
    (hh : t ∈ uIcc a s) :
    ‖X t-Y t-(U t-V' t)‖ ≤
      2*d.localCoeff θ*(inwardFactor D A M*R)*Real.exp (-θ*|t-a|) := by
  have hi := (Arc.sub h k).sub (Arc.sub hu hv)
  have hl := (mul_le_mul_of_nonneg_left P.strength_le
    (zero_le_one.trans (d.local_large ht.1))).trans ht.2.2
  have hm := mul_nonneg j.nonneg hM
  have h₁ : ‖coords D‖ ≤ inwardFactor D A M := by
    unfold inwardFactor
    linarith only [norm_nonneg D.fast,hm]
  have h₂ : ‖D.fast‖ ≤ inwardFactor D A M := by
    unfold inwardFactor
    linarith only [norm_nonneg (coords D),hm]
  have hp := (zero_le_one.trans (j.inward_large hM))
  apply d.inward ht.1 ht.2.1 hi Subset.rfl P.nonneg hl _ _ _ _ t hh
  · rw [mul_assoc]
    exact ((coords D).le_opNorm _).trans (mul_le_mul h₁ hs (norm_nonneg _) hp)
  · exact (D.fast.le_opNorm _).trans (mul_le_mul h₂ ha (norm_nonneg _) hp)
  · rw [mul_assoc]
    exact (D.fast.le_opNorm _).trans (mul_le_mul h₂ hs (norm_nonneg _) hp)
  intro r h'
  exact j.inward_force hr hR hM (hb _ h') (hj _ h')

end Sheet.Jet
end Spectral
end HeatSelection.Switch
