module

public import HeatProof.CutChoice

/-!
# Central segment of a globally minimizing finite path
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


def finish (w : D.Well) (T : ℝ) := late P.p w P.L T

def zone (w : D.Well) (T : ℝ) := Icc P.L (P.finish w T)

def allowance := min (hurdle P.m P.B) (min P.f (D.inertia/4*(P.R/2/2)^2))

theorem allowance_pos : 0 < P.allowance := by
  have := D.inertia_pos
  have := P.rpos
  exact lt_min (hurdle_pos P.m P.bpos) (lt_min P.fpos (by positivity))

theorem before : P.finish w T ≤ T := by
  unfold finish late
  linarith only [P.lpos,P.p.lag_nn w]

theorem long (w : D.Well) (s : ℝ) : ∀ᶠ T : ℝ in atTop, P.L+s ≤ P.finish w T := by
  filter_upwards [eventually_ge_atTop (P.p.lag w+2*P.L+s)] with T hT
  unfold finish late
  linarith only [hT]

namespace Prepared
variable {P} (h : P.Prepared w)

def phase (T : ℝ) (X : ℝ → E g) := h.h.spine X P.L (P.finish w T)
def left (T : ℝ) (X : ℝ → E g) := h.phase T X P.L
def right (T : ℝ) (X : ℝ → E g) := h.phase T X (P.finish w T)
def value (T : ℝ) (X : ℝ → E g) := h.h.energy (h.left T X)

structure Frame (h : P.Prepared w) (T : ℝ) (X : ℝ → E g) : Prop where
  best : w.Best K T X
  strip : h.h.Strip P.τ P.L (P.finish w T) X
  loc : h.h.Located P.out (h.right T X)
  small : |h.value T X| ≤ P.allowance

theorem frames (h : P.Prepared w) :
    ∀ᶠ T in atTop, ∀ X, w.Best K T X → h.Frame T X := by
  filter_upwards [P.long w 0,h.out,h.h.energy_eventually h.vis P.tpos P.p K P.lpos.le
    P.allowance_pos] with T ht ho he X i
  rw [add_zero] at ht
  have hj := h.h.tracked h.track h.cover P.unit ht i.toShot
  exact ⟨i,hj,ho X i hj,(he X i hj _ (left_mem_Icc.mpr ht)).le⟩

theorem vanishing (hc : 0 < c) :
    ∀ᶠ T in atTop, ∀ X, h.Frame T X → |h.value T X| < c := by
  filter_upwards [h.h.energy_eventually h.vis P.tpos P.p K P.lpos.le hc] with T he X i
  exact he X i.best i.strip _ (left_mem_Icc.mpr i.strip.ordered)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
