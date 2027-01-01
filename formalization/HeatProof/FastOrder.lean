module

public import HeatProof.ShearLaunch

/-!
# Uniqueness obstruction at a fast entrance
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

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i


variable {b : Bool}

theorem near_site (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = w.location b) (hr : 0 < r) :
    ∀ᶠ n in atTop, ‖h.left (F n) (Z n)-(w.location b,0)‖ ≤ r := by
  have hk : BoundedBy u K := hu 0 ▸ (i.frame 0).best.state
  have hl := i.left_lim hu
  rw [h.trace_at hk hs] at hl
  filter_upwards [Metric.tendsto_nhds.mp hl r hr] with n hn
  rw [dist_eq_norm] at hn
  exact hn.le

theorem fast_order (j : h.Runs F W) (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = u)
    (hs : h.sigma u = w.location b) (ha : h.h.Shear P.tolerance)
    (hn : ∀ᶠ n in atTop, 0 < h.value (F n) (W n) ∧
      h.value (F n) (W n) < h.value (F n) (Z n))
    (he : ∀ᶠ n in atTop, h.ComparedFast (F n) (Z n) (W n)) : False := by
  obtain ⟨C,hC,hf⟩ := i.exit_bound j hn (he.mono fun _ hh => hh.exit)
  obtain ⟨R,hR,hg⟩ := h.launch_time ha b
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), C*(12*D.inertia*r*P.startFactor) < 1 := by
    have hd : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hh := ((hd.const_mul (12*D.inertia)).mul_const P.startFactor).const_mul C
    rw [mul_zero,zero_mul,mul_zero] at hh
    exact hh.eventually_lt_const zero_lt_one
  obtain ⟨r,hr',hr⟩ := (hr.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hR))).exists
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [i.near_site hu hs hr.1,j.near_site hv hs hr.1,hn,he,hf,
    i.long.eventually (P.long w P.delay)] with n hx hy hn he hf ht
  have hh := he.price hn.2
  have hj := hg _ _ (hx.trans hr.2) (hy.trans hr.2) hh he.entry
  unfold left at hj
  rw [(i.frame n).leg.flow,(j.frame n).leg.flow] at hj
  have hy' := hj.trans (hf _ ⟨le_add_of_nonneg_right P.delay_pos.le,ht⟩
    (add_le_add_right P.delay_large _))
  have hd := h.flat.near_cost b (i.frame n).left_inside (j.frame n).left_inside hx hy
  have hl := he.entry
  rw [abs_of_pos (sub_pos.mpr hh)] at hl
  have hk := hd.trans (mul_le_mul_of_nonneg_left hl (by have := D.inertia_pos;have := hr.1;positivity))
  have hi := hy'.trans (mul_le_mul_of_nonneg_left hk hC)
  rw [← mul_assoc (12*D.inertia*r),← mul_assoc] at hi
  exact (mul_lt_of_lt_one_left (sub_pos.mpr hh) hr').not_ge hi

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
