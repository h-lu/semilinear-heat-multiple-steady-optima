module

public import HeatProof.LateReading

/-!
# Uniform strictly positive outgoing position and velocity at the terminal cut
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


open PrincipalHeat

def Outgoing (h : Patch m w d a δ) (p : Mode g) (K τ L c : ℝ) :=
  ∀ᶠ T in atTop, ∀ X : ℝ → E g, w.Best K T X → h.Strip τ L (late p w L T) X →
    h.Located c (h.spine X L (late p w L T) (late p w L T))

theorem outgoing_small (m : Margin b) (d : Decay D) (a δ : ℝ) (p : Mode g)
    (K : ℝ) (hτ : 0 < τ) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ForSmall (D := D) (fun w =>
      ∀ h : Patch m w d a δ, ∀ η, h.Flat η → h.Visible → h.Readable → h.Outgoing p K τ L c) := by
  obtain ⟨A,c,hA,hc,e,he,hh⟩ := Well.late_reading D p K L (readFactor b d δ a τ) hτ
  refine ⟨c,hc,e,he,?_⟩
  intro w hw h η u hv hr
  obtain ⟨M,hM,hm⟩ := h.right_test u hv hr hτ K hc
  filter_upwards [eventually_ge_atTop (p.lag w+2*A+L+M)] with T ht X hx i
  obtain ⟨r,hq,hy⟩ := hh w hw _ _ hx.toShot (by linarith only [ht,hA,hL,hM])
  apply hm hx i hL (show late p w L T ≤ T by unfold late;linarith only [p.lag_nn w,hL])
    (show L+M ≤ T-p.lag w+r by linarith only [ht,hq.1,hA])
    (by unfold late;linarith only [hq.2])
  rwa [show clearance L (late p w L T) (T-p.lag w+r) = -L-r from by
    unfold clearance late
    rw [min_eq_right (by linarith only [ht,hq.1,hL,hM])]
    ring]

end Datum.Bounds.Patch
end HeatSelection.Switch
