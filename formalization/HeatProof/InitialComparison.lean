module

public import HeatProof.CalibratedSupport

/-!
# Comparison of initial prices for long optimal arcs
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


def initialLip (P : Settings D K) := max ((1+lip P)/P.angle) P.e⁻¹

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem regular_close (j : h.Runs G W)
    (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = v)
    (hr : P.R ≤ ‖h.trace u‖) (hc : initialLip P*‖u-v‖ < c) :
    ∀ᶠ n in atTop, ‖Z n 0-W n 0‖ < c := by
  have ha := P.overlap_lim w i.long j.long
  have hb := (P.remote_lim.comp ha).add (((i.energy.sub j.energy).abs.const_add
    ‖u-v‖).div_const P.e)
  rw [sub_zero,abs_zero,add_zero,zero_add] at hb
  have hd : ‖u-v‖/P.e < c := by
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans_lt hc
  filter_upwards [ha.eventually (eventually_ge_atTop P.first),hb.eventually (gt_mem_nhds hd),
    (i.left_lim hu).norm.eventually (lt_mem_nhds ((half_lt_self P.rpos).trans_le hr))]
    with n hn ht hi
  have he := ((i.frame n).compare_regular (j.frame n) hn le_rfl hi).1 0
    (left_mem_Icc.mpr P.lpos.le)
  rw [hu,hv] at he
  exact he.trans_lt ht

theorem close (j : h.Runs G W)
    (hu : ∀ n, (Z n 0).1 = u) (hv : ∀ n, (W n 0).1 = v)
    (hc : initialLip P*‖u-v‖ < c) : ∀ᶠ n in atTop, ‖Z n 0-W n 0‖ < c := by
  rcases lt_or_ge ‖h.trace u‖ P.R with hr|hr
  swap; · exact i.regular_close j hu hv hr hc
  rcases lt_or_ge ‖h.trace v‖ P.R with hs|hs
  swap
  · rw [norm_sub_rev] at hc
    exact (j.regular_close i hv hu hs hc).mono fun _ hn => by rwa [norm_sub_rev]
  have ha := P.overlap_lim w i.long j.long
  have hx := i.left_lim hu
  have hy := j.left_lim hv
  have hb := (P.remote_lim.comp ha).add (((hx.snd_nhds.sub hy.snd_nhds).abs.const_add
    ‖u-v‖).div_const P.angle)
  rw [zero_add] at hb
  have hd : (‖u-v‖+|(h.trace u).2-(h.trace v).2|)/P.angle < c := by
    have he := h.trace_lip (show BoundedBy u K by rw [← hu 0];exact (i.frame 0).best.state)
      (show BoundedBy v K by rw [← hv 0];exact (j.frame 0).best.state)
    refine lt_of_le_of_lt ?_ hc
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [div_mul_eq_mul_div,add_mul,one_mul]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl ((le_max_right _ _).trans he)) P.cpos.le
  filter_upwards [ha.eventually (eventually_ge_atTop P.length),hb.eventually (gt_mem_nhds hd),
    hx.norm.eventually_le_const hr,hy.norm.eventually_le_const hs] with n hn ht hi hj
  have he := ((i.frame n).compare_angle (j.frame n) hn le_rfl hi hj).1 0
    (left_mem_Icc.mpr P.lpos.le)
  rw [hu,hv] at he
  exact he.trans_lt ht

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
