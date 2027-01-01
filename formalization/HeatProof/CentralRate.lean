module

public import HeatProof.ExceptionalTiming

/-!
# A nonzero asymptotic coefficient for the energy of the central comparison orbit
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


def exponent (u : H g) := h.multiplier u*w.rate false

theorem exponent_pos (u : H g) : 0 < h.exponent u :=
  mul_pos (h.multiplier_pos u) (h.h.roots false).1.pos

def LimitAlong (u : H g) (a : ℝ → (ℝ → E g) → ℝ) (v : ℝ) :=
  ∀ ⦃F Z⦄, h.Runs F Z → (∀ n, (Z n 0).1 = u) → Tendsto (fun n => a (F n) (Z n)) atTop (𝓝 v)

theorem log_limit (hu : BoundedBy u K) (hs : -w.d < h.sigma u) :
    ∃ v, h.LimitAlong u (h.logTime (h.multiplier u)) v := by
  obtain ⟨q,hq⟩ := h.timing hu hs
  obtain ⟨F,Z,i,hz,_⟩ := h.selected hu
  obtain ⟨v,hv⟩ := (hq i hz).exists_limit
  exact ⟨v,fun _ _ j hw => (hq j hw).follows hv⟩

def scaledEnergy (u : H g) (T : ℝ) (X : ℝ → E g) :=
  h.value T X*Real.exp (h.exponent u*T)

theorem energy_limit (hu : BoundedBy u K) (hs : -w.d < h.sigma u) :
    ∃ v, v ≠ 0 ∧ h.LimitAlong u (h.scaledEnergy u) v := by
  obtain ⟨v,hv⟩ := h.log_limit hu hs
  rcases le_or_gt (h.sigma u) 0 with ha|ha
  · refine ⟨Real.exp v,(Real.exp_pos _).ne',fun F Z i hz => ?_⟩
    apply (hv i hz).rexp.congr'
    filter_upwards [i.positive hz ha] with n hn
    rw [logTime,Real.exp_add,Real.exp_log hn]
    rfl
  refine ⟨-Real.exp v,(neg_neg_of_pos (Real.exp_pos _)).ne,fun F Z i hz => ?_⟩
  apply (hv i hz).rexp.neg.congr'
  filter_upwards [i.negative hz ha] with n hn
  rw [logTime,Real.exp_add,← Real.log_neg_eq_log,Real.exp_log (neg_pos.mpr hn),neg_mul,neg_neg]
  rfl

end Prepared

end Settings

end Datum
end HeatSelection.Switch
