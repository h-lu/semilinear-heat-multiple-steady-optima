module

public import HeatProof.InnerAngle

/-!
# Constants to be chosen uniformly before limiting the set of tuned parameters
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


/-- All positive scales here are independent of the well and the horizon. -/
structure Settings (D : Datum g) (K : ℝ) where
  b : Bounds D
  m : Margin b
  d : Decay D
  p : Mode g
  a : ℝ
  δ : ℝ
  τ : ℝ
  θ : ℝ
  η : ℝ
  L : ℝ
  out : ℝ
  angle : ℝ
  R : ℝ
  ξ : ℝ
  B : ℝ
  length : ℝ
  first : ℝ
  last : ℝ
  e : ℝ
  f : ℝ
  nn : 0 ≤ K
  apos : 0 < a
  dpos : 0 < δ
  tpos : 0 < τ
  slow : 40*δ ≤ θ
  fast : 2*θ ≤ τ
  unit : 1 < L
  opos : 0 < out
  cpos : 0 < angle
  rpos : 0 < R
  bpos : 0 < B
  below : B ≤ out
  inner : B ≤ (R/2)/(2*ratio m)
  length_pos : 0 < length
  first_pos : 0 < first
  last_pos : 0 < last
  epos : 0 < e
  fpos : 0 < f
  slope : opening m η (b.radius d δ a) ≤ min (1/4) (θ/100)

namespace Settings
variable (P : Settings D K)

def speed := pace P.m P.B/2
theorem speed_pos : 0 < P.speed := half_pos (pace_pos P.m P.bpos)
theorem lpos : 0 < P.L := one_pos.trans P.unit
theorem ordered : P.δ < P.θ := by linarith only [P.dpos,P.slow]
theorem hpos : 0 < P.θ := P.dpos.trans P.ordered
theorem separated : 0 < P.τ-P.θ := by linarith only [P.fast,P.hpos]

structure Prepared (P : Settings D K) (w : D.Well) : Prop where
  h : Patch P.m w P.d P.a P.δ
  flat : h.Flat P.η
  vis : h.Visible
  read : h.Readable
  slim : w.Slim
  track : h.planeLift.Tracks P.τ
  rates : h.Rates P.τ P.θ
  cover : Covered P.b P.d P.δ P.a P.τ P.p K P.L w
  out : h.Outgoing P.p K P.τ P.L P.out
  angle : h.Angle K P.L P.τ P.θ P.length P.angle
  narrow : h.Narrow P.angle P.R P.ξ
  size : w.d ≤ P.B/2
  entry : h.RegularEntry K P.L P.τ P.θ P.first P.speed P.e
  exit : h.RegularExit P.p K P.L P.τ P.θ P.last P.speed P.f

end Settings

end Datum
end HeatSelection.Switch
