module

public import HeatProof.UniformOperators

/-!
# Actual Hamiltonian coefficients at the two tied optima
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


open Spectral

/-- True denotes the nonzero well. False denotes the zero well. -/
def site (i : Bool) := if i then w.a else 0
def input (i : Bool) := if i then w.b else 0
def price (i : Bool) := if i then w.p else basePrice D.test w.ε w.l
def shifted (i : Bool) := if i then w.r else 0

theorem zero_triple : Triple (D.task w.ε w.β) 0 0 (basePrice D.test w.ε w.l) := by
  refine ⟨w.range.zero,base_adjoint D.test w.ep w.bp w.l,?_⟩
  have h := cut_ae (du_le_dx D.hg) (basePrice D.test w.ε w.l)
  rw [base_input D.test D.hg] at h
  filter_upwards [h,Lp.coeFn_zero ℝ 2 (du g)] with ξ he hh
  rw [← he,hh,Pi.zero_apply,neg_zero]

theorem at_site (i : Bool) : Triple (D.task w.ε w.β) (w.site i) (w.input i) (w.price i) := by
  cases i
  · exact w.zero_triple
  exact w.triple

def lin (i : Bool) := Classical.choice ((w.at_site i).linearized w.model)
def V (i : Bool) := frame D.hg (w.lin i)

theorem V_sym (i : Bool) : Symplectic (w.V i) := frame_sym _ _

theorem price_eq (i : Bool) : w.price i = basePrice D.test w.ε w.l - w.shifted i := by
  cases i <;> simp [price,shifted,r]

def watch (g : Geometry) : Space g → ℝ := (exterior g).indicator (fun _ => 1)

def potentialAt (i : Bool) (ξ : Space g) := 1 + w.ε * slope (w.site i ξ)

def weightAt (i : Bool) (ξ : Space g) :=
  w.β*watch g ξ - w.l*D.N ξ*bend (w.site i ξ) +
    w.ε*bend (w.site i ξ)*w.shifted i ξ

theorem lin_Q (i : Bool) : ActsAs (w.lin i).Q (w.potentialAt i) := by
  intro x
  filter_upwards [(w.lin i).potential x] with ξ hh
  rw [hh,task,reaction_deriv]
  rfl

theorem lin_M (i : Bool) : ActsAs (w.lin i).M (w.weightAt i) := by
  intro x
  filter_upwards [(w.lin i).weight x,base_ae D.test w.ε w.l,
    Lp.coeFn_sub (basePrice D.test w.ε w.l) (w.shifted i)] with ξ hh hb hs
  rw [hh,multiplier,w.price_eq,hs,Pi.sub_apply,hb,task,reaction_second,weightAt]
  simp only [family]
  have he : (exterior g).indicator (fun _ => w.β) ξ = w.β*watch g ξ := by
    by_cases hi : ξ ∈ exterior g <;> simp [watch,hi]
  rw [he]
  have hp := w.ep
  field_simp
  ring

end Datum.Well
end HeatSelection.Switch
