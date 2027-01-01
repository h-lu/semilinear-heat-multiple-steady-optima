module

public import HeatProof.PrincipalReading

/-!
# A finite-horizon implication from one late state reading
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


variable {η c : ℝ}
open PrincipalHeat

def readFactor (b : Bounds D) (d : Decay D) (δ a τ : ℝ) :=
  ‖D.read‖*(Sheet.trackingFactor d τ*innerSize b d δ a τ)

theorem Strip.read_bound {h : Patch m w d a δ} (i : h.Strip τ L U X)
    (ht : t ∈ Icc L U) :
    D.read (X t)-D.read (h.restore (h.spine X L U t)) ≤
      readFactor b d δ a τ*Real.exp (-τ*clearance L U t) := by
  rw [← map_sub,readFactor,mul_assoc ‖D.read‖]
  exact (le_abs_self _).trans ((D.read.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (i.close ht) (norm_nonneg _)))

def Located (_h : Patch m w d a δ) (c : ℝ) (x : Spectral.Phase) :=
  c ≤ x.1 ∧ c^2/(2*ratio m) ≤ x.2

theorem Located.smaller {h : Patch m w d a δ} (hx : h.Located c x) (hq : 0 ≤ q) (hl : q ≤ c) :
    h.Located q x :=
  ⟨hl.trans hx.1,(div_le_div_of_nonneg_right (pow_le_pow_left₀ hq hl _)
    (mul_pos two_pos (ratio_pos m)).le).trans hx.2⟩

theorem right_test (u : h.Flat η) (hv : h.Visible) (hr : h.Readable)
    (hτ : 0 < τ) (K : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ {T L U r : ℝ} {X : ℝ → E g},
      w.Best K T X → h.Strip τ L U X → 0 ≤ L → U ≤ T → L+M ≤ r → r ≤ U →
      3*c+readFactor b d δ a τ*Real.exp (-τ*clearance L U r) ≤ D.read (X r) →
      h.Located c (h.spine X L U U) := by
  obtain ⟨B,hB,h₁⟩ := h.early_visit hv hτ K hc
  have hd := D.inertia_pos
  have hp := m.coef_pos
  obtain ⟨N,hN,h₂⟩ := h.interior_energy hv hτ K
    (lt_min (show 0 < D.inertia/4*c^2 by positivity)
      (show 0 < m.coef/16*(c^2)^2 by positivity))
  refine ⟨max B N,lt_max_of_lt_left hB,?_⟩
  intro T L U r X hx i hl hu hM hr' he
  have hB' := (add_le_add_right (le_max_left B N) L).trans hM
  have hN' := (add_le_add_right (le_max_right B N) L).trans (hM.trans hr')
  obtain ⟨s,hs,hh⟩ := h₁ hx i hl hu hB' hr'
  have hi : r ∈ Icc L U := ⟨hs.1.trans hs.2,hr'⟩
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp (h₂ hx i hl hu (by linarith only [hN']) r hi)
  have hq := h.detected u hr (i.inside hi) hc (abs_lt.mp h₃).2.le
    (by linarith only [he,i.read_bound hi])
  exact i.leg.to_right u (Icc_subset_Icc_left hs.1) ⟨hs.2,hr'⟩ hc hh hq (abs_lt.mp h₄).1.le

end Datum.Bounds.Patch
end HeatSelection.Switch
