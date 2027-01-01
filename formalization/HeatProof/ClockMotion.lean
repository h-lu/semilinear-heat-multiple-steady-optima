module

public import HeatProof.ClockScale

/-!
# Comparing the two observed scalar motions on a common time interval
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

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l


variable {η A B c : ℝ} (u : h.Flat η) (p : Dial)

theorem observe (s : ℝ) : HasDerivAt (p ∘ z) (p (h.dynamics (z s))) s :=
  p.hasFDerivAt.comp_hasDerivAt s (l.deriv s)

include u

theorem time_lip (hs : s ∈ S) (ht : t ∈ S) : ‖z s-z t‖ ≤ |s-t| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (l.deriv r).hasDerivWithinAt)
    (fun r hr => u.motion_bound (l.inside r hr)) l.convex ht hs
  rwa [one_mul,Real.norm_eq_abs] at hh

theorem speed_lower (hs : s ∈ S) (ht : t ∈ S)
    (hp : 2*c ≤ p (h.dynamics (z s))) (hd : 2*‖p‖*|s-t| ≤ c) :
    c ≤ p (h.dynamics (z t)) := by
  have he := p.le_opNorm (h.dynamics (z s)-h.dynamics (z t))
  rw [map_sub,Real.norm_eq_abs] at he
  have hh := mul_le_mul_of_nonneg_left ((u.vector_lip (z s) (z t)).trans
    (mul_le_mul_of_nonneg_left (l.time_lip u hs ht) (by norm_num))) (norm_nonneg p)
  linarith only [hp,hd,hh,abs_le.mp he]

theorem order (k : h.Leg S y) (hs : Icc A B ⊆ S)
    (hv : ∀ s ∈ Icc A B, ∀ t ∈ Icc A B, p (z s) = p (y t) →
      p (h.dynamics (y t)) < p (h.dynamics (z s))) :
    Overtakes (p ∘ z) (p ∘ h.dynamics ∘ z) (p ∘ y) (p ∘ h.dynamics ∘ y) A B ‖p‖ := by
  refine ⟨l.observe p,k.observe p,hv,fun t ht => ?_⟩
  exact (p.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (u.motion_bound (l.inside _ (hs ht))))

end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
