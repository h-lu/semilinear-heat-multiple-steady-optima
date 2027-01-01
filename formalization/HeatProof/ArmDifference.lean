module

public import HeatProof.StripArm

/-!
# Tracking differences with constants uniform in the tuned data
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

variable {θ A B : ℝ}


structure Rates (h : Patch m w d a δ) (τ θ : ℝ) : Prop where
  track : h.planeLift.Tracks θ
  add : δ+θ ≤ τ
  small : w.params.K a ≤ 1

theorem rates_lim (m : Margin b) (d : Decay D) (δ : ℝ) (ht : 0 < θ) (hk : θ ≤ d.k)
    (hr : δ+θ ≤ τ) :
    ∀ᶠ u in D.localizing, ∀ h : Patch m u.2 d u.1 δ, h.Rates τ θ := by
  filter_upwards [tracking_lim d δ ht hk,D.K_lim.eventually_le_const one_pos] with u h₁ h₂ h
  exact ⟨h₁ h.fit,hr,h₂⟩

def shadowFactor (d : Decay D) (δ : ℝ) := 1+6*d.coeff δ+3*Sheet.smoothFactor d δ

def armFactor (b : Bounds D) (d : Decay D) (δ a τ θ : ℝ) :=
  2*d.localCoeff θ*(Sheet.Jet.inwardFactor D 1 (tracker b d δ a τ)*shadowFactor d δ)

include h in
theorem shadow_large : 1 ≤ shadowFactor d δ := by
  unfold shadowFactor
  linarith only [d.coeff_large h.planeLift.pos,Sheet.Jet.smooth_nn (P := h.planeLift)]

theorem shadow_edge (he : ‖X 0-Y 0‖ ≤ R) (hx : ‖x-y‖ ≤ R) :
    ‖X 0-Y 0-(h.shadow x 0-h.shadow y 0)‖ ≤ shadowFactor d δ*R := by
  have hh := Sheet.Jet.smooth_nn (P := h.planeLift)
  have hc := zero_le_one.trans (d.coeff_large h.planeLift.pos)
  have hr := (norm_nonneg _).trans hx
  rw [shadow_zero,shadow_zero,shadowFactor]
  apply (norm_sub_le _ _).trans
  linarith only [he,h.restore_lip x y,mul_le_mul_of_nonneg_left hx hc,mul_nonneg hh hr]

theorem shadow_space (hx : ‖x-y‖ ≤ R) (t : ℝ) :
    PairBound (h.shadow x t-h.shadow y t) (shadowFactor d δ*R*Real.exp (δ*|t|)) := by
  have hh := Sheet.Jet.smooth_nn (P := h.planeLift)
  have hc := zero_le_one.trans (d.coeff_large h.planeLift.pos)
  have hr := (norm_nonneg _).trans hx
  apply (h.shadow_spatial x y t).mono
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  unfold shadowFactor
  linarith only [hr,mul_le_mul_of_nonneg_left hx hh,mul_nonneg hc hr]

namespace Arm
variable {h} (i : h.Arm τ s X x)
include i

theorem tracking (j : h.Arm τ s Y y) (u : h.Rates τ θ)
    (he : ‖X 0-Y 0‖ ≤ R) (hx : ‖x-y‖ ≤ R)
    (hs : ‖X s-Y s-(h.shadow x s-h.shadow y s)‖ ≤ R*Real.exp (-θ*|s|))
    (ht : t ∈ uIcc 0 s) :
    ‖X t-Y t-(h.shadow x t-h.shadow y t)‖ ≤ armFactor b d δ a τ θ*R*Real.exp (-θ*|t|) := by
  have hr := (norm_nonneg _).trans hx
  have hm := tracker_pos b d δ h.fit.positive i.pos
  have hp := zero_le_one.trans h.shadow_large
  have hf := zero_le_one.trans (d.local_large u.track.1)
  have hh := h.jet.inward u.track u.add (mul_nonneg hp hr) hm.le i.orbit j.orbit
    (h.shadow_arc x _) (h.shadow_arc y _) (h.shadow_edge he hx)
    (by rw [sub_zero];exact hs.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hr h.shadow_large) (Real.exp_pos _).le))
    (fun r _ => by rw [sub_zero];exact h.shadow_space hx r)
    (fun r ht' => by rw [sub_zero];exact j.close r ht') ht
  rw [sub_zero] at hh
  apply hh.trans
  have hc : Sheet.Jet.inwardFactor D (w.params.K a) (tracker b d δ a τ) ≤
      Sheet.Jet.inwardFactor D 1 (tracker b d δ a τ) :=
    add_le_add_right (mul_le_mul_of_nonneg_right u.small hm.le) _
  rw [armFactor,mul_assoc (2*d.localCoeff θ) _ R,mul_assoc _ (shadowFactor d δ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (mul_nonneg hp hr)) (by positivity)) (Real.exp_pos _).le

end Arm

end Datum.Bounds.Patch
end HeatSelection.Switch
