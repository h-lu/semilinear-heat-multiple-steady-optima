module

public import HeatProof.ComponentPair

/-!
# The genuine shifted vector field and its localization
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


open Spectral Local
namespace Datum
variable {D : Datum g}

structure Params (D : Datum g) where
  ε : ℝ
  β : ℝ
  l : ℝ

def Well.params (w : D.Well) : Params D := ⟨w.ε,w.β,w.l⟩

def reference (D : Datum g) : Params D := ⟨0,0,D.threshold⟩

namespace Params
variable (p : Params D) {a δ : ℝ} {d : Decay D} {X Y : E g}

def load (X : E g) := p.l • D.mulN (Slope X.1) - p.β • outside g X.1 -
    p.ε • multSlope X.1 X.2

def force (X : E g) : E g :=
  (-(p.ε • Shape X.1),D.threshold • D.mulN X.1-p.load X)

def rhs (X : E g) := D.ref X+p.force X

theorem rhs_eq (X : E g) : p.rhs X =
    (inside D.hg X.2-X.1-p.ε • Shape X.1,X.2-p.load X) := by
  change (inside D.hg X.2-X.1+-(p.ε • Shape X.1),
    -(D.threshold • D.mulN X.1)+X.2+(D.threshold • D.mulN X.1-p.load X)) = _
  congr 1 <;> abel

def adjust : Op g := (D.threshold-p.l) • D.mulN+p.β • outside g

def costateL (a : ℝ) := ‖p.adjust‖+|p.l| * (‖D.mulN‖*(3*a*a))+|p.ε| * 3
def costateK (a : ℝ) := 0+|p.l| * (‖D.mulN‖*(3*a))+|p.ε| * 9
def L (a : ℝ) := |-p.ε| * 1+p.costateL a
def K (a : ℝ) := |-p.ε| * 1+p.costateK a

def state : Local.Component g (|-p.ε| * 1) (|-p.ε| * 1) := (Local.reaction curved g).scale (-p.ε)

def costate (ha : 0 ≤ a) : Local.Component g (p.costateL a) (p.costateK a) :=
  ((Local.Component.linear p.adjust).plus (((Local.reaction (softened ha) g).post D.mulN).scale p.l)).plus
    ((Local.product g).scale p.ε)

def localForce (ha : 0 ≤ a) : E g → E g := p.state.pair (p.costate ha)
def jac (ha : 0 ≤ a) : E g → Mat g := p.state.jac (p.costate ha)

theorem L_nn (ha : 0 ≤ a) : 0 ≤ p.L a := add_nonneg p.state.pos (p.costate ha).pos
theorem K_nn (ha : 0 ≤ a) : 0 ≤ p.K a := add_nonneg p.state.second (p.costate ha).second

structure Valid (d : Decay D) (a δ : ℝ) : Prop where
  positive : 0 < a
  unit : a ≤ 1
  pos : 0 < δ
  twice : 2*δ ≤ d.k
  small : d.coeff δ*p.L a ≤ 1/2
  smaller : d.coeff (2*δ)*p.L a ≤ 1/2

namespace Valid
variable {p} (h : p.Valid d a δ)

def sheet : Sheet d δ (p.L a) :=
  p.state.sheet (p.costate h.positive.le) h.pos h.twice h.small

def jet : h.sheet.Jet (p.K a) :=
  p.state.jet (p.costate h.positive.le) h.pos h.twice h.small h.smaller

theorem field_eq : h.sheet.field = p.localForce h.positive.le := rfl
theorem J_eq : h.jet.J = p.jac h.positive.le := rfl

end Valid

end Params
end Datum
end HeatSelection.Switch
