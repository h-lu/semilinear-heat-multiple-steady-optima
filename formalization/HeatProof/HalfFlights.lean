module

public import HeatProof.OutgoingLimit

/-!
# Half-line limits of the two ends of minimizing central segments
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


theorem flight_data (t : ℝ) : Continuous (fun x => h.flight x t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hi := ((tendsto_iff_norm_sub_tendsto_zero.mp (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)).const_mul (18*‖coords D‖*d.coeff δ)).mul_const (Real.exp (δ*|t|))
  rw [mul_zero,zero_mul] at hi
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => h.flight_bound y x t) hi

theorem shadow_data (t : ℝ) : Continuous (fun x => h.shadow x t) :=
  h.restore_cont.comp (h.flight_data t)

theorem shadow_tendsto {F : Filter ℝ} {i : Bool}
    (ht : Tendsto (h.flight x) F (𝓝 (w.location i,0))) :
    Tendsto (h.shadow x) F (𝓝 (w.point i)) := by
  rw [← h.restore_point]
  exact (h.restore_cont.tendsto _).comp ht

end Datum.Bounds.Patch

namespace Datum.Settings.Prepared
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well} {P : D.Settings K} (h : P.Prepared w)
    {u : H g}

theorem ahead (hu : BoundedBy u K) : h.h.Leg (Ici 0) (h.h.flight (h.trace u)) := by
  obtain ⟨F,Z,i,_,hx,_⟩ := h.selected hu
  apply h.h.leg (convex_Ici _)
  intro r hr
  apply le_of_tendsto (((h.h.flight_data r).tendsto _).comp hx).norm
  filter_upwards [i.long.eventually (P.long w (2*r))] with n hn
  exact ((i.frame n).strip.left hr (by linarith only [hn])).central.inside _
    right_mem_uIcc

theorem behind : h.h.Leg (Iic 0) (h.h.flight h.goal) := by
  obtain ⟨F,Z,i,_,_,hx⟩ := h.selected (origin P)
  apply h.h.leg (convex_Iic _)
  intro r hr
  apply le_of_tendsto (((h.h.flight_data r).tendsto _).comp hx).norm
  filter_upwards [i.long.eventually (P.long w (2*(-r)))] with n hn
  have hh := ((i.frame n).strip.right (neg_nonneg.mpr hr) (by linarith only [hn])).central
  rw [neg_neg] at hh
  exact hh.inside _ right_mem_uIcc

end Datum.Settings.Prepared
end HeatSelection.Switch
