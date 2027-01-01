module

public import HeatProof.ArrivalRate

/-!
# Aligned coordinates of the whole-line lift through a time cut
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


def project (_h : Patch m w d a δ) (Z : E g) := w.unchart (coords D Z)

theorem project_bound (Z : E g) : ‖h.project Z‖ ≤ 3*‖coords D‖*‖Z‖ := by
  rw [mul_assoc]
  exact (w.unchart_size h.first h.second _).trans
    (mul_le_mul_of_nonneg_left ((coords D).le_opNorm Z) (by norm_num))

theorem project_restore (x : Spectral.Phase) : h.project (h.restore x) = x := by
  rw [project,restore,Sheet.project,w.unchart_chart h.head]

theorem project_well (i : Bool) : h.project (w.point i) = (w.location i,0) := by
  rw [← h.restore_point i,h.project_restore]

def follow (X : ℝ → E g) (s t : ℝ) := h.flight (h.project (X s)) (t-s)

theorem follow_flow (X : ℝ → E g) (s r t : ℝ) :
    h.flight (h.follow X s r) t = h.follow X s (r+t) := by
  rw [follow,follow,flight_add,sub_add_eq_add_sub]

theorem restore_follow (X : ℝ → E g) (s t : ℝ) :
    h.restore (h.follow X s t) = h.planeLift.shadow X s t := by
  rw [follow,h.lift_flight,project,w.chart_unchart h.head,Sheet.shadow,sub_eq_neg_add]

theorem follow_eq (X : ℝ → E g) (s t : ℝ) :
    h.follow X s t = h.project (h.planeLift.shadow X s t) := by
  rw [← h.restore_follow,h.project_restore]

def spine (X : ℝ → E g) (L U : ℝ) := h.follow X ((L+U)/2)

theorem spine_mid (X : ℝ → E g) (L U : ℝ) :
    h.spine X L U ((L+U)/2) = h.project (X ((L+U)/2)) := by
  rw [spine,follow,sub_self,flight_zero]

def clearance (L U t : ℝ) := min (t-L) (U-t)

theorem clearance_nn (ht : t ∈ Icc L U) : 0 ≤ clearance L U t :=
  le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)

theorem middle (hu : L ≤ U) : (L+U)/2 ∈ Icc L U := by
  constructor <;> linarith only [hu]

theorem clearance_eq (L U t : ℝ) :
    clearance L U t = (U-L)/2-|t-(L+U)/2| := by
  unfold clearance
  rcases le_total t ((L+U)/2) with ht|ht
  · rw [min_eq_left (by linarith only [ht] : t-L ≤ U-t),abs_of_nonpos (sub_nonpos.mpr ht)]
    ring
  rw [min_eq_right (by linarith only [ht] : U-t ≤ t-L),abs_of_nonneg (sub_nonneg.mpr ht)]
  ring

theorem decay_eq (τ L U t M : ℝ) :
    M*Real.exp (-τ*((U-L)/2))*Real.exp (τ*|t-(L+U)/2|) =
      M*Real.exp (-τ*clearance L U t) := by
  rw [mul_assoc,← Real.exp_add,clearance_eq]
  ring_nf

end Datum.Bounds.Patch
end HeatSelection.Switch
