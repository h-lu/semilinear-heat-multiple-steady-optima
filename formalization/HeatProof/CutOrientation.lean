module

public import HeatProof.BeforeVisit

/-!
# The sign of the limiting incoming branch at the left cut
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


theorem descending (hc : 0 < c) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → c ≤ (h.left T X).1 →
      (h.h.dynamics (h.left T X)).1 < 0 ∧ (h.left T X).2 < 0 := by
  obtain ⟨M,_,hm⟩ := h.h.early_visit h.vis P.tpos K hc
  have hp : 0 < P.m.coef/16*(c^2)^2 := by have := P.m.coef_pos;positivity
  filter_upwards [P.long w M,h.vanishing hp] with T ht he X i hx
  obtain ⟨t,hj,hh⟩ := hm i.best i.strip P.lpos.le P.before ht le_rfl
  exact i.leg.from_right h.flat i.start hj hj.1 hc hx hh
    (abs_le.mp (he X i).le).1

structure Runs (h : P.Prepared w) (T : ℕ → ℝ) (X : ℕ → ℝ → E g) : Prop where
  long : Tendsto T atTop atTop
  frame : ∀ n, h.Frame (T n) (X n)

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem subseq {σ : ℕ → ℕ} (hσ : StrictMono σ) : h.Runs (F ∘ σ) (Z ∘ σ) :=
  ⟨i.long.comp hσ.tendsto_atTop,fun n => i.frame (σ n)⟩

theorem energy : Tendsto (fun n => h.value (F n) (Z n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [i.long.eventually (h.vanishing hr)] with n hn
  simpa only [Real.dist_eq,sub_zero] using hn _ (i.frame n)

theorem incoming (hx : Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 x)) :
    h.h.Incoming x := by
  have hi := le_of_tendsto hx.norm (Eventually.of_forall (fun n => (i.frame n).left_inside))
  have he : h.h.energy x = 0 := tendsto_nhds_unique
    (((h.h.energy_deriv hi).continuousAt.tendsto).comp hx) i.energy
  have hz (hq : x.1 = 0) : x.2 = 0 := by
    have hu := h.flat.below (show |x.1| ≤ h.h.extent from (norm_fst_le x).trans hi)
      (show |x.2| ≤ h.h.extent from (norm_snd_le x).trans hi) he.le
    simpa only [wellsProduct,hq,zero_mul,abs_zero,mul_zero,abs_nonpos_iff] using hu
  refine ⟨hi,he,fun hq => ?_,fun hq => ?_⟩
  · rcases hq.eq_or_lt with hy|hy
    · exact (hz hy).ge
    apply ge_of_tendsto hx.snd_nhds
    filter_upwards [hx.fst_nhds.eventually_le_const hy] with n hn
    exact ((i.frame n).cross hn).2.le
  rcases hq.eq_or_lt with hy|hy
  · exact (hz hy.symm).le
  apply le_of_tendsto hx.snd_nhds
  filter_upwards [hx.fst_nhds.eventually_const_le (half_lt_self hy),
    i.long.eventually (h.descending (half_pos hy))] with n hn hh
  exact (hh _ (i.frame n) hn).2.le

end Runs
end Prepared

end Settings

end Datum
end HeatSelection.Switch
