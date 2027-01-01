module

public import HeatProof.ComponentRules

/-!
# A pair of spatial components as a perturbation of the Dirichlet graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral

namespace Local
variable {a b c x y r L K A M : ℝ}

variable {u v h k : H g} {X Y Z : E g} {R B : ℝ}


namespace Component
variable {D : Datum g} {d : Decay D} {δ : ℝ}
    (p : Component g L K) (q : Component g A B)

def pair (x : E g) := (p.field x,q.field x)
def jac (x : E g) : Mat g := (p.grad x).prod (q.grad x)

theorem both {x : E g} (h₁ : ‖x.1‖ ≤ c) (h₂ : ‖x.2‖ ≤ M) : ‖x‖ ≤ c+M :=
  max_le (h₁.trans (le_add_of_nonneg_right ((norm_nonneg _).trans h₂)))
    (h₂.trans (le_add_of_nonneg_left ((norm_nonneg _).trans h₁)))

theorem pair_lip (x y : E g) : ‖p.pair q x-p.pair q y‖ ≤ (L+A)*‖x-y‖ := by
  rw [add_mul]
  exact both (p.lip x y) (q.lip x y)

theorem pair_size (x : E g) : ‖p.jac q x‖ ≤ L+A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg p.pos q.pos)
  intro z
  rw [add_mul]
  exact both (p.size x z) (q.size x z)

theorem pair_change (hg : Allowed g) (hb : PairBound (X-Y) R) :
    ‖p.jac q X-p.jac q Y‖ ≤ (K+B)*R := by
  have hr := pair_nn hg hb
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (add_nonneg p.second q.second) hr)
  intro z
  rw [add_mul,add_mul]
  exact both (p.change hb hr z) (q.change hb hr z)

theorem pair_error (hg : Allowed g) (hb : PairBound (X-Y) R) :
    ‖p.pair q X-p.pair q Y-p.jac q Y (X-Y)‖ ≤ (K+B)*R*‖X-Y‖ := by
  have hr := pair_nn hg hb
  rw [add_mul,add_mul]
  exact both (p.remain hb hr) (q.remain hb hr)

variable (hδ : 0 < δ) (ht : 2*δ ≤ d.k) (hs : d.coeff δ * (L+A) ≤ 1/2)
    (hs' : d.coeff (2*δ) * (L+A) ≤ 1/2)

def sheet : Sheet d δ (L+A) where
  field := p.pair q
  zero := Prod.ext p.zero q.zero
  lip := p.pair_lip q
  nonneg := add_nonneg p.pos q.pos
  pos := hδ
  rate := by linarith only [hδ,ht]
  small := hs

def jet : (p.sheet q hδ ht hs).Jet (K+B) where
  J := p.jac q
  nonneg := add_nonneg p.second q.second
  bounded := p.pair_size q
  change := fun _ _ _ => p.pair_change q D.hg
  remain := fun _ _ _ => p.pair_error q D.hg
  twice := ht
  small := hs'

end Component

end Local
end HeatSelection.Switch
