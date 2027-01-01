module

public import HeatProof.FastEntry

/-!
# Common-horizon comparisons with an error proportional to the actual difference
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


def spread (P : Settings D K) := armFactor P.b P.d P.δ P.a P.τ P.θ+6*P.d.coeff P.δ
def attenuation (P : Settings D K) (w : D.Well) (T : ℝ) :=
  farScale P.τ P.θ (P.span w T) (diffFactor P.d P.δ P.a P.τ w P.b) *
    spread P * Real.exp (P.δ*P.span w T)

structure Linked (h : P.Prepared w) (T R : ℝ) (X Y : ℝ → E g) : Prop where
  one : h.Frame T X
  two : h.Frame T Y
  same : (X 0).1 = (Y 0).1
  entry : h.h.Entry K P.L P.τ P.θ (P.span w T) R X Y (h.left T X) (h.left T Y)
  exit : h.h.EndPair P.p K P.L P.τ P.θ (-(P.span w T)) R
    (fun t => X (P.finish w T+t)) (fun t => Y (P.finish w T+t)) (h.right T X) (h.right T Y)
  peak : ∃ t ∈ P.zone w T, R = farScale P.τ P.θ (P.span w T)
    (diffFactor P.d P.δ P.a P.τ w P.b)*‖X t-Y t‖

theorem Frame.link {h : P.Prepared w} (i : h.Frame T X) (j : h.Frame T Y)
    (he : (X 0).1 = (Y 0).1) : ∃ R, h.Linked T R X Y := by
  have hc := (i.strip.orbit.1.sub j.strip.orbit.1).norm
  obtain ⟨t,ht,hp⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr i.strip.ordered) hc
  have hj : 2*P.span w T ≤ P.finish w T-P.L := by unfold span;linarith
  have hx := i.strip.aligned_left j.strip h.rates i.span_nn hj
    (M := ‖X t-Y t‖) (fun _ hr => hp hr)
  have hy := i.strip.aligned_right j.strip h.rates i.span_nn hj
    (M := ‖X t-Y t‖) (fun _ hr => hp hr)
  exact ⟨_,i,j,he,h.h.entry_of_shots i.best.toShot j.best.toShot h.slim P.lpos.le i.span_nn
    (i.near le_rfl) (j.near le_rfl) hx,h.h.end_of_shots P.p i.best.toShot j.best.toShot
    h.slim (i.far le_rfl) (j.far le_rfl) hy,t,ht,by unfold farScale;ring⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
