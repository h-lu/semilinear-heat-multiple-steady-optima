module

public import HeatProof.ShapeSecant

/-!
# State and adjoint as the coupled ground pair
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}

namespace Fits
variable (h : b.Fits w)


abbrev Q : Op g := (fits_pair h).Q

def q (w : D.Well) (ξ : Space g) := w.R ξ / w.A ξ

theorem ratio : ActsAs h.Q (q w) := by
  intro x
  filter_upwards [(fits_pair h).action x,Lp.coeFn_neg w.A,Lp.coeFn_neg w.R] with ξ he ha hr
  rw [show h.Q x ξ = _ from he,ha,hr,Pi.neg_apply,Pi.neg_apply,neg_div_neg_eq,q]

include h in
theorem bounds : ∀ᵐ ξ ∂dx g, b.bottom ≤ q w ξ ∧ |q w ξ| ≤ b.top := by
  filter_upwards [(fits_pair h).quotient,Lp.coeFn_neg w.A,Lp.coeFn_neg w.R] with ξ he ha hr
  rw [ha,hr,Pi.neg_apply,Pi.neg_apply,neg_div_neg_eq] at he
  exact he

theorem diagQ : Diagonal h.Q := (fits_pair h).diag

theorem unit : h.Q w.A = w.R := by
  have hh := (fits_pair h).apply
  rwa [map_neg,neg_inj] at hh

theorem recover : h.Q w.a = w.r := by
  calc
    _ = h.Q (w.d • w.A) := congrArg h.Q w.unscale_a.symm
    _ = _ := by rw [map_smul,h.unit,w.unscale_r]

def W := (inside D.hg).comp h.Q - w.ε • K.op w.a
def M := w.l • D.mulN.comp (L.op w.a) - w.β • outside g -
  w.ε • (multSlope w.a).comp h.Q

theorem diagW : Diagonal h.W :=
  ((show Diagonal (inside D.hg) from ⟨_,inside_ae _⟩).comp h.diagQ).sub ((K.diag _).smul _)

theorem diagM : Diagonal h.M :=
  ((((show Diagonal D.mulN from ⟨_,D.mulN_ae⟩).comp (L.diag _)).smul _).sub
    ((show Diagonal (outside g) from ⟨_,outside_ae _⟩).smul _)).sub
    (((show Diagonal (multSlope w.a) from ⟨_,multSlope_ae _⟩).comp h.diagQ).smul _)

theorem state : Dirichlet w.a (w.a-h.W w.a) := by
  rw [W,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,h.recover,secant_action]
  change Dirichlet _ (w.a - (inject D.hg (cut (du_le_dx D.hg) w.r) - w.ε • Shape w.a))
  rw [w.feedback,sub_sub_eq_add_sub]
  exact w.state_graph

theorem adjoint : Dirichlet (h.Q w.a) (h.Q w.a-h.M w.a) := by
  rw [M,sub_apply,sub_apply,smul_apply,smul_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,h.recover,shrink_action]
  exact w.adjoint_graph

theorem state_unit : Dirichlet (-w.A) (-w.A-h.W (-w.A)) := by
  have hh := h.state.smul (-w.d⁻¹)
  rw [smul_sub,neg_smul,neg_smul,← map_smul,← map_neg] at hh
  exact hh

theorem adjoint_unit : Dirichlet (h.Q (-w.A)) (h.Q (-w.A)-h.M (-w.A)) := by
  have hh := h.adjoint.smul (-w.d⁻¹)
  simp only [smul_sub,← map_smul,neg_smul] at hh
  exact hh

end Fits
end Datum.Bounds
end HeatSelection.Switch
