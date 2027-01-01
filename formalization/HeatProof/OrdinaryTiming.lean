module

public import HeatProof.OrdinaryReading

/-!
# Ordinary timing functions at the two signs of the central energy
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


def entryGap (u : H g) := (h.sigma u+w.d)/2

theorem entryGap_pos (hs : -w.d < h.sigma u) : 0 < h.entryGap u := by
  unfold entryGap
  linarith only [hs]

theorem Runs.single_cross {h : P.Prepared w} {F : ℕ → ℝ} {Z : ℕ → ℝ → E g} (i : h.Runs F Z)
    (hu : ∀ n, (Z n 0).1 = u) (hs : -w.d < h.sigma u) (hh : h.sigma u ≤ 0)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∀ᶠ n in atTop, ClockBound (P.L+B) (P.finish w (F n)-A)
      (w.rate false) (h.h.passConstant false (h.entryGap u))
      (h.h.passWeight false*|h.value (F n) (Z n)|)
      (h.phase (F n) (Z n) (P.L+B)).1 (h.phase (F n) (Z n) (P.finish w (F n)-A)).1 := by
  have hl : h.entryGap u-w.d < (h.trace u).1 := by
    change h.entryGap u-w.d < h.sigma u
    unfold entryGap
    linarith only [hs]
  filter_upwards [i.long.eventually (P.long w (B+A)),i.positive hu hh,
    (i.left_lim hu).fst_nhds.eventually_const_le hl] with n ht hp hi
  have hm : P.L+B ≤ P.finish w (F n)-A := by linarith only [ht]
  have hj : Icc (P.L+B) (P.finish w (F n)-A) ⊆ P.zone w (F n) :=
    Icc_subset_Icc (le_add_of_nonneg_right hb) (sub_le_self _ ha)
  have hk := i.frame n
  rw [abs_of_pos hp]
  suffices hh : ∀ r ∈ Icc (P.L+B) (P.finish w (F n)-A),
      h.h.energy (h.phase (F n) (Z n) r) = h.value (F n) (Z n) ∧
      0 < (h.phase (F n) (Z n) r).2 ∧
      h.entryGap u ≤ |(h.phase (F n) (Z n) r).1-w.location true| by
    simpa only [show w.location false = 0 from rfl,sub_zero] using!
      hk.leg.pass_clock h.flat false (h.entryGap_pos hs) hp hm hj hh
  intro r hr
  have hn := hj hr
  refine ⟨hk.conserve hn,hk.rising hp hn,?_⟩
  have hv : (h.left (F n) (Z n)).1 ≤ (h.phase (F n) (Z n) r).1 :=
    (hk.increases hp).monotoneOn hk.start hn hn.1
  change _ ≤ |_- -w.d|
  exact le_trans (by linarith only [hi,hv]) (le_abs_self _)

theorem crossing_time (hu : BoundedBy u K) (hs : -w.d < h.sigma u) (hr : h.sigma u < 0) :
    h.Timing u 1 (h.ordinaryRead u position (h.h.passWeight false)) := by
  intro F Z i hz
  apply i.ordinary hz hs position (h.flat.pass_pos false) (M := h.h.passConstant false (h.entryGap u))
  · filter_upwards [eventually_ge_atTop 0] with A ha
    exact ⟨h.ahead_neg hu hr ha,h.behind_pos (neg_nonpos.mpr ha)⟩
  filter_upwards [eventually_ge_atTop 0] with A ha
  exact i.single_cross hz hs hr.le ha ha

theorem turning_time (hu : BoundedBy u K) (hs : 0 < h.sigma u) :
    h.Timing u 1 (h.ordinaryRead u (h.h.velocity false) (h.h.normalization false)) := by
  obtain ⟨r,j⟩ := h.h.tight_turn
  intro F Z i hz
  apply i.ordinary hz ((neg_neg_of_pos w.d_pos).trans hs) (h.h.velocity false)
    (h.flat.norm_pos false) (M := h.h.bendConstant) (h.turn_signs hu hs j.toTurning)
  filter_upwards [i.confine hz hs j.pos,eventually_ge_atTop 0] with A hc ha
  filter_upwards [hc,i.negative hz hs,i.long.eventually (P.long w (A+A))] with n hn he ht
  rw [abs_of_neg he]
  exact (i.frame n).leg.bend_clock h.flat j he (by linarith only [ht])
    (fun t h₁ => ⟨(i.frame n).conserve (trimmed _ _ _ ha h₁),hn _ h₁⟩)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
