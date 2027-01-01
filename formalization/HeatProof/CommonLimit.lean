module

public import HeatProof.EntryPairing

/-!
# Passing to a common limiting initial shot in the pairing inequality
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


structure Swift (h : P.Prepared w) (T : ℝ) (X : ℝ → E g) : Prop where
  frame : h.Frame T X
  large : P.length ≤ P.span w T
  launch : h.Departure false (h.left T X)
  remote : P.remote (P.span w T) ≤ P.angle/2*‖h.left T X-(w.location false,0)‖

def liftRay (x : Spectral.Phase) := x.2⁻¹ • (h.h.restore x-h.h.restore 0)

theorem trace_of_sigma_zero (hu : BoundedBy u K) (hs : h.sigma u = 0) : h.trace u = 0 :=
  h.trace_at (b := false) hu hs

namespace Runs
variable {h} {F G : ℕ → ℝ} {Z W : ℕ → ℝ → E g} (i : h.Runs F Z)
include i

theorem swift (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0) :
    ∀ᶠ n in atTop, h.Swift (F n) (Z n) := by
  filter_upwards [((P.span_lim w).comp i.long).eventually (eventually_ge_atTop P.length),
    i.launch (b := false) hu hs,
    i.long.eventually (h.negligible (half_pos P.cpos))] with n hl hd hr
  exact ⟨i.frame n,hl,hd,hr _ (i.frame n) _⟩

theorem vanish (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0) :
    Tendsto (fun n => h.left (F n) (Z n)) atTop (𝓝 0) :=
  h.trace_of_sigma_zero (i.bound_start hu) hs ▸ i.left_lim hu

theorem approach (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0)
    (j : h.Swift T X) (hx : (X 0).1 = u) :
    ∀ᶠ n in atTop, h.CommonStart T X (F n) (Z n) := by
  have he := (i.vanish hu hs).snd_nhds
  filter_upwards [((P.span_lim w).comp i.long).eventually (eventually_ge_atTop (P.span w T)),
    i.launch (b := false) hu hs, he.eventually_le_const j.launch.positive] with n hl hd hv
  exact j.frame.common (i.frame n) (hx.trans (hu n).symm) j.large hl
    j.launch hd hv j.remote

theorem lift_limit (hu : ∀ n, (Z n 0).1 = u) (hs : h.sigma u = 0) (T : ℝ) (X : ℝ → E g) :
    Tendsto (fun n => h.lifted T X (F n) (Z n) 0) atTop (𝓝 (h.liftRay (h.left T X))) := by
  simp only [lifted,Params.increment,shadow_zero]
  exact tendsto_const_nhds.smul (tendsto_const_nhds.sub
    (h.h.restore_cont.continuousAt.tendsto.comp (i.vanish hu hs)))

end Runs

theorem Swift.pair {h : P.Prepared w} (i : h.Swift T X) (j : h.Swift U Y)
    (hu : (X 0).1 = u) (hv : (Y 0).1 = u) (hs : h.sigma u = 0)
    (hr : 0 ≤ r) (ht : r+1 ≤ P.span w T) (hw : r+1 ≤ P.span w U) :
    |symp (h.liftRay (h.left T X)) (h.liftRay (h.left U Y))| ≤ P.pairingError r+
      (P.driftFull w r+P.driftLocal w r)*((h.left T X).2+(h.left U Y).2) := by
  obtain ⟨F,Z,k,hk,_⟩ := h.selected (hu ▸ i.frame.best.state)
  have he := symp_cont.continuousAt.tendsto.comp ((k.lift_limit hk hs T X).prodMk_nhds
    (k.lift_limit hk hs U Y))
  apply le_of_tendsto he.abs
  filter_upwards [k.approach hk hs i hu,k.approach hk hs j hv] with n hi hj
  exact hi.pairing hj hr ht hw

end Prepared

end Settings

end Datum
end HeatSelection.Switch
