module

public import HeatProof.InwardTracking

/-!
# Either end of a central interval in time coordinates relative to that cut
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


def shadow (x : Spectral.Phase) (t : ℝ) := h.restore (h.flight x t)

@[simp] theorem shadow_zero (x : Spectral.Phase) : h.shadow x 0 = h.restore x := by
  rw [shadow,flight_zero]

theorem shadow_path (x : Spectral.Phase) : h.shadow x = h.planeLift.path (w.chart x) :=
  funext fun t => h.lift_flight x t

theorem shadow_arc (x : Spectral.Phase) (S : Set ℝ) : h.planeLift.Orbit S (h.shadow x) := by
  rw [h.shadow_path]
  exact (h.planeLift.entire _).1.mono (subset_univ S)

theorem shadow_bound (x y : Spectral.Phase) (t : ℝ) :
    ‖h.shadow x t-h.shadow y t‖ ≤ 6*d.coeff δ*‖x-y‖*Real.exp (δ*|t|) := by
  rw [h.shadow_path,h.shadow_path]
  apply (h.planeLift.path_bound _ _ _).trans
  rw [← map_sub]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left (w.chart_size h.length (x-y))
    (zero_le_one.trans (d.coeff_large h.planeLift.pos))]

theorem shadow_spatial (x y : Spectral.Phase) (t : ℝ) :
    PairBound (h.shadow x t-h.shadow y t) (3*Sheet.smoothFactor d δ*‖x-y‖*Real.exp (δ*|t|)) := by
  rw [h.shadow_path,h.shadow_path]
  apply (h.planeLift.path_sup _ _ _).mono
  rw [← map_sub]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left (w.chart_size h.length (x-y))
    (Sheet.Jet.smooth_nn (P := h.planeLift))]

def tracker (b : Bounds D) (d : Decay D) (δ a τ : ℝ) :=
  Sheet.trackingFactor d τ*innerSize b d δ a τ

theorem tracker_pos (b : Bounds D) (d : Decay D) (δ : ℝ) (ha : 0 < a) (ht : 0 < τ) :
    0 < tracker b d δ a τ := mul_pos (Sheet.tracking_pos d ht) (inner_pos _ _ _ ha ht)

structure Arm (h : Patch m w d a δ) (τ s : ℝ) (X : ℝ → E g) (x : Spectral.Phase) : Prop where
  pos : 0 < τ
  orbit : h.planeLift.Orbit (uIcc 0 s) X
  central : h.Leg (uIcc 0 s) (h.flight x)
  close : ∀ t ∈ uIcc 0 s,
    ‖X t-h.shadow x t‖ ≤ tracker b d δ a τ*Real.exp (-τ*|t|)

namespace Strip
variable {h} (i : h.Strip τ L U X)
include i

theorem arm (hr : ∀ t ∈ uIcc 0 s, r+t ∈ Icc L U ∧ clearance L U (r+t) = |t|) :
    h.Arm τ s (fun t => X (r+t)) (h.spine X L U r) := by
  have hj : uIcc 0 s ⊆ (fun t => r+t) ⁻¹' Icc L U := fun _ ht => (hr _ ht).1
  have hv : h.planeLift.Orbit (uIcc 0 s) (fun t => X (r+t)) :=
    ((Arc.shift i.orbit r).mono hj)
  refine ⟨i.pos,hv,h.leg (convex_Icc _ _) (fun t ht => ?_),fun t ht => ?_⟩
  · rw [i.leg.flow]
    exact i.inside (hr t ht).1
  rw [shadow,i.leg.flow,← (hr t ht).2]
  exact i.close (hr t ht).1

theorem left (hs : 0 ≤ s) (hl : 2*s ≤ U-L) :
    h.Arm τ s (fun t => X (L+t)) (h.spine X L U L) := by
  apply i.arm
  rw [uIcc_of_le hs]
  intro t ht
  refine ⟨⟨le_add_of_nonneg_right ht.1,by linarith only [ht.2,hl,hs]⟩,?_⟩
  rw [clearance,add_sub_cancel_left,abs_of_nonneg ht.1,min_eq_left (by linarith only [ht.2,hl])]

theorem right (hs : 0 ≤ s) (hl : 2*s ≤ U-L) :
    h.Arm τ (-s) (fun t => X (U+t)) (h.spine X L U U) := by
  apply i.arm
  rw [uIcc_of_ge (neg_nonpos.mpr hs)]
  intro t ht
  refine ⟨⟨by linarith only [ht.1,hl,hs],add_le_of_nonpos_right ht.2⟩,?_⟩
  rw [clearance,abs_of_nonpos ht.2,min_eq_right (by linarith only [ht.1,hl])]
  ring

end Strip

end Datum.Bounds.Patch
end HeatSelection.Switch
