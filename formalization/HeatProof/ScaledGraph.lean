module

public import HeatProof.ActualRates

/-!
# Applying the two linear Hamiltonians to the normalized stationary pair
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

def pair : E g := (w.A,w.R)

def linearRhs (i : Bool) : E g :=
  (w.A+w.ε • w.H₂ - (w.lin i).Q w.A,
    (w.lin i).M w.A + (w.lin i).Q w.R - w.R + w.loadUnit)

def scaledRhs (i : Bool) := (w.d^2)⁻¹ • w.linearRhs i

theorem linear_graph (i : Bool) : Graph (w.V i) w.pair (w.linearRhs i) := by
  have ha := w.state_graph.smul w.d⁻¹
  rw [smul_sub,smul_add,smul_comm w.d⁻¹ w.ε,← map_smul] at ha
  have hr := (green_iff D.hg).mp w.R_eq.symm
  have hu : inside D.hg w.R = inject D.hg w.u :=
    congrArg (inject D.hg) w.feedback_unit
  simp only [Graph,V,frame,blocks_apply,pair,linearRhs,hu]
  constructor
  · convert ha using 1
    simp only [A]; abel
  convert hr using 1; abel

theorem scaled_graph (i : Bool) :
    Graph (w.V i) w.pair (w.d^2 • w.scaledRhs i) := by
  rw [scaledRhs,smul_inv_smul₀ (pow_ne_zero _ w.d_pos.ne')]
  exact w.linear_graph i

theorem H₂_ae : ∀ᵐ ξ ∂dx g, w.H₂ ξ = (w.d)⁻¹ * shape (w.a ξ) := by
  filter_upwards [Lp.coeFn_smul (w.d)⁻¹ (Shape w.a),Shape_ae w.a] with ξ h he
  rw [H₂,h,Pi.smul_apply,smul_eq_mul,he]

theorem loadUnit_ae : ∀ᵐ ξ ∂dx g, w.loadUnit ξ =
    w.l*D.N ξ*(w.d⁻¹*slope (w.a ξ)) - w.β*watch g ξ*w.A ξ -
      w.ε*slope (w.a ξ)*w.R ξ := by
  filter_upwards [w.load_ae,Lp.coeFn_smul w.d⁻¹ w.load,w.a_ae,w.r_ae] with ξ h he ha hr
  rw [loadUnit,he,Pi.smul_apply,smul_eq_mul,h,hr]
  unfold watch
  have hd := w.d_pos
  rw [ha]
  field_simp

theorem scaled_ae (i : Bool) : ∀ᵐ ξ ∂dx g,
    (w.scaledRhs i).1 ξ = (w.d^2)⁻¹ *
      (w.A ξ + w.ε * (w.d⁻¹ * shape (w.a ξ)) - w.potentialAt i ξ*w.A ξ) ∧
    (w.scaledRhs i).2 ξ = (w.d^2)⁻¹ *
      (w.weightAt i ξ*w.A ξ + w.potentialAt i ξ*w.R ξ - w.R ξ +
      (w.l*D.N ξ*(w.d⁻¹*slope (w.a ξ))-w.β*watch g ξ*w.A ξ-w.ε*slope (w.a ξ)*w.R ξ)) := by
  filter_upwards [Lp.coeFn_smul ((w.d^2)⁻¹) (w.linearRhs i).1,
    Lp.coeFn_smul ((w.d^2)⁻¹) (w.linearRhs i).2,
    Lp.coeFn_sub (w.A+w.ε • w.H₂) ((w.lin i).Q w.A),
    Lp.coeFn_add w.A (w.ε • w.H₂),Lp.coeFn_smul w.ε w.H₂,w.H₂_ae,w.lin_Q i w.A,
    Lp.coeFn_add ((w.lin i).M w.A+(w.lin i).Q w.R-w.R) w.loadUnit,
    Lp.coeFn_sub ((w.lin i).M w.A+(w.lin i).Q w.R) w.R,
    Lp.coeFn_add ((w.lin i).M w.A) ((w.lin i).Q w.R),
    w.lin_M i w.A,w.lin_Q i w.R,w.loadUnit_ae]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  rw [scaledRhs,Prod.smul_fst,Prod.smul_snd,h₁,h₂]
  simp only [linearRhs,Pi.smul_apply,smul_eq_mul,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,
    Pi.add_apply,Pi.sub_apply,and_self]

end Datum.Well
end HeatSelection.Switch
