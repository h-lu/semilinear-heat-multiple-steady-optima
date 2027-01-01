module

public import HeatProof.CentralFlight

/-!
Conservation along the exact central dynamics on an interval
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


structure Leg (h : Patch m w d a δ) (S : Set ℝ) (z : ℝ → Spectral.Phase) : Prop where
  convex : Convex ℝ S
  flow : ∀ s t, h.flight (z s) t = z (s+t)
  inside : ∀ t ∈ S, ‖z t‖ ≤ h.extent

theorem leg {S : Set ℝ} (hc : Convex ℝ S) (he : ∀ t ∈ S, ‖h.flight x t‖ ≤ h.extent) :
    h.Leg S (h.flight x) := ⟨hc,h.flight_add x,he⟩

namespace Leg
variable {h} {S I : Set ℝ} {z y : ℝ → Spectral.Phase} (l : h.Leg S z)
include l

theorem mono (hi : I ⊆ S) (hc : Convex ℝ I) : h.Leg I z :=
  ⟨hc,l.flow,fun t ht => l.inside t (hi ht)⟩

theorem recover (s t : ℝ) : h.flight (z s) (t-s) = z t := by
  rw [l.flow,add_sub_cancel]

theorem fixed {i : Bool} (hs : z s = (w.location i,0)) (t : ℝ) :
    z t = (w.location i,0) := by rw [← l.recover s t,hs,h.flight_fixed]

theorem deriv (t : ℝ) : HasDerivAt z (h.dynamics (z t)) t := by
  have hh : z = h.flight (z 0) := funext fun r => by rw [l.flow,zero_add]
  rw [hh]
  exact h.flight_deriv _ _

theorem cont : Continuous z := continuous_iff_continuousAt.mpr fun t => (l.deriv t).continuousAt

theorem qderiv (t : ℝ) : HasDerivAt (fun s => (z s).1) (h.dynamics (z t)).1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (l.deriv t)

theorem vderiv (t : ℝ) : HasDerivAt (fun s => (z s).2) (h.dynamics (z t)).2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (l.deriv t)

theorem pos_le (ht : t ∈ S) : |(z t).1| ≤ h.extent := (max_le_iff.mp (l.inside t ht)).1
theorem vel_le (ht : t ∈ S) : |(z t).2| ≤ h.extent := (max_le_iff.mp (l.inside t ht)).2

theorem energy_deriv (ht : t ∈ S) : HasDerivAt (h.energy ∘ z) 0 t := by
  have he := (h.energy_deriv (l.inside t ht)).comp_hasDerivAt t (l.deriv t)
  rw [h.hamilton_eq,mul_comm (h.dynamics (z t)).1,sub_self,mul_zero] at he
  exact he

theorem conserve (hs : s ∈ S) (ht : t ∈ S) : h.energy (z s) = h.energy (z t) := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (fun _ h' => (l.energy_deriv h').hasDerivWithinAt)
    (C := 0) (by simp) l.convex ht hs
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hh
  exact hh


end Leg

end Datum.Bounds.Patch
end HeatSelection.Switch
