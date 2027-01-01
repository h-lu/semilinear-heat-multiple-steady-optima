module

public import HeatProof.Follow

/-!
# Interior tracking on the time interval left after both fixed margins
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


def innerSize (b : Bounds D) (d : Decay D) (δ a τ : ℝ) :=
  min a (b.radius d δ a/(1+3*‖coords D‖*(1+Sheet.trackingFactor d τ)))

theorem inner_pos (b : Bounds D) (d : Decay D) (δ : ℝ) (ha : 0 < a) (ht : 0 < τ) :
    0 < innerSize b d δ a τ := by
  have hp := Sheet.tracking_pos d ht
  exact lt_min ha (div_pos (radius_positive b d δ ha) (by positivity))

structure Strip (h : Patch m w d a δ) (τ L U : ℝ) (X : ℝ → E g) : Prop where
  ordered : L ≤ U
  track : h.planeLift.Tracks τ
  orbit : h.planeLift.Orbit (Icc L U) X
  bound : ∀ r ∈ Icc L U, ‖X r‖ ≤ innerSize b d δ a τ

namespace Strip
variable {h} (i : h.Strip τ L U X)
include i

theorem pos : 0 < τ := i.track.1
theorem size : 0 < innerSize b d δ a τ := inner_pos _ _ _ h.fit.positive i.pos

theorem close (ht : t ∈ Icc L U) : ‖X t-h.restore (h.spine X L U t)‖ ≤
    Sheet.trackingFactor d τ*innerSize b d δ a τ*Real.exp (-τ*clearance L U t) := by
  rw [spine,h.restore_follow,← decay_eq]
  exact h.planeLift.close_to i.track i.orbit Subset.rfl (middle i.ordered)
    (by linarith) (by linarith) (i.bound L (left_mem_Icc.mpr i.ordered))
    (i.bound U (right_mem_Icc.mpr i.ordered)) t ht

theorem inside (ht : t ∈ Icc L U) : ‖h.spine X L U t‖ ≤ h.extent := by
  have hp := i.size
  have hc := Sheet.tracking_pos d i.pos
  let R := innerSize b d δ a τ
  have he := (i.close ht).trans (mul_le_of_le_one_right (mul_pos hc hp).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr i.pos.le) (clearance_nn ht))))
  have hx := norm_le_norm_sub_add (h.restore (h.spine X L U t)) (X t)
  rw [norm_sub_rev] at hx
  rw [← h.project_restore (h.spine X L U t)]
  apply (h.project_bound _).trans
  have hu : R*(1+3*‖coords D‖*(1+Sheet.trackingFactor d τ)) ≤ h.extent :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh : ‖h.restore (h.spine X L U t)‖ ≤ (1+Sheet.trackingFactor d τ)*R := by
    unfold R;linarith only [hx,he,i.bound _ ht]
  have hv := mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*‖coords D‖ by positivity)
  linarith only [hu,hv,show 0 < R from hp]

theorem leg : h.Leg (Icc L U) (h.spine X L U) :=
  ⟨convex_Icc _ _,h.follow_flow _ _,fun _ ht => i.inside ht⟩

theorem shorten (hs : L ≤ s) (ht : t ≤ U) (hst : s ≤ t) :
    h.Strip τ s t X := by
  have hi := Icc_subset_Icc hs ht
  exact ⟨hst,i.track,Arc.mono i.orbit hi,fun r hr => i.bound r (hi hr)⟩

end Strip

end Datum.Bounds.Patch
end HeatSelection.Switch
