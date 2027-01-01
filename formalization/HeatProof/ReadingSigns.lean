module

public import HeatProof.LogAccuracy

/-!
# Signs of the observations at inward cuts of the limiting branches
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)


theorem trace_ends (hu : BoundedBy u K) (hs : -w.d < h.sigma u) :
    Tendsto (h.h.flight (h.trace u)) atTop (𝓝 0) := by
  have he := h.enter_site hu
  rw [h.destination_false.mpr hs] at he
  exact he

theorem return_zero :
    Tendsto (fun A : ℝ => h.h.flight h.goal (-A)) atTop (𝓝 0) :=
  h.leave_site.comp tendsto_neg_atTop_atBot

theorem ahead_neg (hu : BoundedBy u K) (hs : h.sigma u < 0) (ht : 0 ≤ t) :
    (h.h.flight (h.trace u) t).1 < 0 := by
  have l := h.ahead hu
  have he : h.h.energy (h.h.flight (h.trace u) 0) = 0 := by
    rw [flight_zero];exact (h.trace_incoming hu).energy
  have hh : t ∈ Ici (0:ℝ) := ht
  have hz : (0:ℝ) ∈ Ici (0:ℝ) := le_rfl
  refine lt_of_le_of_ne (l.zero_left h.flat hz hh he false (by rw [flight_zero];exact hs.le)) ?_
  intro hx
  have hv := h.flat.below (l.pos_le hh) (l.vel_le hh) ((l.conserve hh hz).trans he).le
  rw [wellsProduct,hx,zero_mul,abs_zero,mul_zero,abs_nonpos_iff] at hv
  have hf := l.fixed (s := t) (i := false) (Prod.ext hx hv) 0
  rw [flight_zero] at hf
  exact hs.ne (congrArg Prod.fst hf)

theorem turn_signs (hu : BoundedBy u K) (hs : 0 < h.sigma u) (j : h.h.Turning r) :
    ∀ᶠ A in atTop, h.h.velocity false (h.h.flight (h.trace u) A) < 0 ∧
      0 < h.h.velocity false (h.h.flight h.goal (-A)) := by
  obtain ⟨s,he⟩ := eventually_atTop.mp (h.turn_ends hu hs j.pos)
  let p := h.h.velocity false
  have hd := fun t => (h.ahead hu).observe p t
  have ha : StrictMonoOn (p ∘ h.h.flight (h.trace u)) (Ici s) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici s) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact j.accel_pos (he t (interior_subset ht)).1
  have hb : StrictMonoOn (p ∘ h.h.flight h.goal) (Iic (-s)) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) (fun t _ =>
      (h.behind.observe p t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(h.behind.observe p t).deriv]
    have hi := (he (-t) (le_neg.mpr (interior_subset ht))).2
    rw [neg_neg] at hi
    exact j.accel_pos hi
  have hl := (p.continuous.tendsto 0).comp (h.turns_to_zero hu hs)
  have hr := (p.continuous.tendsto 0).comp h.return_zero
  rw [map_zero] at hl hr
  filter_upwards [eventually_ge_atTop s] with A hA
  have hi := lt_add_one A
  have hj := hA.trans hi.le
  constructor
  · refine (ha hA hj hi).trans_le (ge_of_tendsto hl ?_)
    filter_upwards [eventually_ge_atTop (A+1)] with t ht
    exact ha.monotoneOn hj (hj.trans ht) ht
  refine lt_of_le_of_lt (le_of_tendsto hr ?_) (hb (neg_le_neg hj) (neg_le_neg hA) (neg_lt_neg hi))
  filter_upwards [eventually_ge_atTop (A+1)] with t ht
  exact hb.monotoneOn (neg_le_neg (hj.trans ht)) (neg_le_neg hj) (neg_le_neg ht)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
