module

public import HeatProof.SplitReadings

/-!
# Uniform errors in the two durations measured by the same conserved energy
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


theorem first_time (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u ≤ -w.d) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ s, h.Split (F n) (Z n) s →
      |(h.index u:ℝ)*w.rate true*(s-P.L)+Real.log (h.value (F n) (Z n))| ≤ B := by
  have hp := h.flat.pass_pos true
  have hi := i.positive hu (hs.trans (neg_nonpos.mpr w.d_pos.le))
  obtain ⟨A,hA,hl⟩ := i.initial_reading hu hs
  obtain ⟨B,hB,hr⟩ := bounded_read
    (read_right hp i.energy hi tendsto_const_nhds (half_pos w.d_pos))
  have hk := h.index_pos u
  have hh := h.flat.pass_nonneg true (w.d/2)
  refine ⟨(h.index u:ℝ)*(h.h.passConstant true (w.d/2)+A+B),by positivity,?_⟩
  filter_upwards [hl,hr] with n hn hm s j
  have he := j.left_clock.balance hh j.first_short hn hm
  have hd := mul_le_mul_of_nonneg_left he hk.le
  rwa [← abs_of_pos hk,← abs_mul,abs_of_pos hk,mul_add,← mul_assoc _ (h.index u:ℝ)⁻¹,
    mul_inv_cancel₀ hk.ne',one_mul,← mul_assoc] at hd

theorem second_time (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u ≤ -w.d) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ s, h.Split (F n) (Z n) s →
      |w.rate false*(P.finish w (F n)-s)+Real.log (h.value (F n) (Z n))| ≤ B := by
  have hp := h.flat.pass_pos false
  have hi := i.positive hu (hs.trans (neg_nonpos.mpr w.d_pos.le))
  obtain ⟨A,hA,hl⟩ := bounded_read
    (read_left hp i.energy hi tendsto_const_nhds (by linarith only [w.d_pos] : -w.d/2 < 0))
  obtain ⟨B,hB,hr⟩ := bounded_read (read_right hp i.energy hi i.right_lim.fst_nhds h.goal_pos)
  have hh := h.flat.pass_nonneg false (w.d/2)
  refine ⟨h.h.passConstant false (w.d/2)+A+B,by positivity,?_⟩
  filter_upwards [hl,hr] with n hn hm s j
  exact j.right_clock.unit hh j.last_short hn hm

end Runs

end Prepared

end Settings

end Datum
end HeatSelection.Switch
