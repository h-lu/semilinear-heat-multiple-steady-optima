module

public import HeatProof.CutComparison

/-!
# The limiting exit is common and the limiting entry is Lipschitz in the initial state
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


theorem right_unique (j : h.Runs G W)
    (hx : Tendsto (fun n => h.right (F n) (Z n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => h.right (G n) (W n)) atTop (𝓝 y)) :
    x = y := by
  have ha := P.overlap_lim w i.long j.long
  have hb := (P.remote_lim.comp ha).add ((i.energy.sub j.energy).abs.div_const P.f)
  rw [sub_zero,abs_zero,zero_div,zero_add] at hb
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto (hx.sub hy).norm hb ?_
  filter_upwards [ha.eventually (eventually_ge_atTop P.last)] with n hn
  exact (le_max_right _ _).trans ((i.frame n).compare_exit (j.frame n) hn le_rfl)

theorem left_regular (j : h.Runs G W)
    (hu : Tendsto (fun n => (Z n 0).1) atTop (𝓝 u))
    (hv : Tendsto (fun n => (W n 0).1) atTop (𝓝 v))
    (hx : Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => h.left (G n) (W n)) atTop (𝓝 y))
    (hr : P.R/2 < ‖x‖) : ‖x-y‖ ≤ ‖u-v‖/P.e := by
  have ha := P.overlap_lim w i.long j.long
  have hb := (P.remote_lim.comp ha).add (((hu.sub hv).norm.add
    (i.energy.sub j.energy).abs).div_const P.e)
  rw [sub_zero,abs_zero,add_zero,zero_add] at hb
  refine le_of_tendsto_of_tendsto (hx.sub hy).norm hb ?_
  filter_upwards [ha.eventually (eventually_ge_atTop P.first),
    hx.norm.eventually (lt_mem_nhds hr)] with n hn hi
  exact ((i.frame n).compare_regular (j.frame n) hn le_rfl hi).2

theorem left_small (j : h.Runs G W)
    (hu : Tendsto (fun n => (Z n 0).1) atTop (𝓝 u))
    (hv : Tendsto (fun n => (W n 0).1) atTop (𝓝 v))
    (hx : Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => h.left (G n) (W n)) atTop (𝓝 y))
    (hr : ‖x‖ < P.R) (hs : ‖y‖ < P.R) : ‖x-y‖ ≤ 2/P.angle*‖u-v‖ := by
  have ha := P.overlap_lim w i.long j.long
  have hb := (P.remote_lim.comp ha).add (((hu.sub hv).norm.add
    (hx.snd_nhds.sub hy.snd_nhds).abs).div_const P.angle)
  rw [zero_add] at hb
  apply h.narrow.absorb h.flat P.cpos (i.incoming hx) (j.incoming hy) hr.le hs.le
  refine le_of_tendsto_of_tendsto (hx.sub hy).norm hb ?_
  filter_upwards [ha.eventually (eventually_ge_atTop P.length),
    hx.norm.eventually_le_const hr,hy.norm.eventually_le_const hs] with n hn hi hj
  exact ((i.frame n).compare_angle (j.frame n) hn le_rfl hi hj).2

theorem left_bound (j : h.Runs G W)
    (hu : Tendsto (fun n => (Z n 0).1) atTop (𝓝 u))
    (hv : Tendsto (fun n => (W n 0).1) atTop (𝓝 v))
    (hx : Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => h.left (G n) (W n)) atTop (𝓝 y)) :
    ‖x-y‖ ≤ max (2/P.angle) P.e⁻¹*‖u-v‖ := by
  rcases lt_or_ge ‖x‖ P.R with hr|hr
  · rcases lt_or_ge ‖y‖ P.R with hs|hs
    · exact (i.left_small j hu hv hx hy hr hs).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [norm_sub_rev,norm_sub_rev u]
    refine (j.left_regular i hv hu hy hx ((half_lt_self P.rpos).trans_le hs)).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine (i.left_regular j hu hv hx hy ((half_lt_self P.rpos).trans_le hr)).trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
