module

public import HeatProof.ScaledGraph

/-!
# Exact quadratic-scale residual at zero and the nonzero well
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


def inverseScale := w.ε/w.d

theorem S_raw : ∀ᵐ ξ ∂dx g, w.S ξ = (w.d^2)⁻¹ * shape (w.a ξ) := by
  filter_upwards [Lp.coeFn_smul ((w.d^2)⁻¹) (Shape w.a),Shape_ae w.a] with ξ h he
  rw [S,h,Pi.smul_apply,smul_eq_mul,he]

theorem raw_zero :
    ∀ᵐ ξ ∂dx g, (w.scaledRhs false).1 ξ = w.inverseScale*w.S ξ ∧
      (w.scaledRhs false).2 ξ = -(w.l*D.N ξ*w.A ξ*w.J ξ) -
        w.inverseScale*w.A ξ*shrink (w.a ξ)*w.R ξ := by
  filter_upwards [w.scaled_ae false,Lp.coeFn_zero ℝ 2 (dx g),w.a_ae,w.J_ae,w.S_raw]
    with ξ he h₀ ha hj hs
  rw [he.1,he.2,hj,hs]
  simp only [potentialAt,weightAt,site,shifted,Bool.false_eq_true,↓reduceIte,h₀,
    Pi.zero_apply,slope_zero,bend_zero,mul_zero,one_mul,mul_one,add_zero,inverseScale]
  have hd := w.d_pos
  have hh := root_pos (w.d*w.A ξ)
  rw [ha]
  unfold slope shrink shape
  constructor <;> field_simp <;> ring

theorem cubic_slope (x : ℝ) : slope x - bend x*x = x^3*bend x := by
  have hp := root_pos x
  unfold slope bend
  field_simp
  rw [root_sq]
  ring

theorem raw_a :
    ∀ᵐ ξ ∂dx g, (w.scaledRhs true).1 ξ = -(w.inverseScale*w.J ξ) ∧
      (w.scaledRhs true).2 ξ = w.l*D.N ξ*(w.A ξ)^3*bend (w.a ξ) +
        w.inverseScale*bend (w.a ξ)*w.R ξ*w.A ξ := by
  filter_upwards [w.scaled_ae true,w.a_ae,w.r_ae,w.J_ae,w.S_raw] with ξ he ha hr hj hs
  rw [he.1,he.2,hj,hs]
  simp only [potentialAt,weightAt,site,shifted,↓reduceIte,inverseScale,hr]
  have hd := w.d_pos
  rw [ha]
  constructor
  · have ht := slope_id (w.d*w.A ξ)
    rw [div_eq_mul_inv] at ht
    have hp := root_pos (w.d*w.A ξ)
    field_simp
    field_simp at ht
    linarith only [congrArg (w.ε * ·) ht]
  have hh := cubic_slope (w.d*w.A ξ)
  field_simp
  linarith only [congrArg (w.l*D.N ξ * ·) hh]

end Datum.Well
end HeatSelection.Switch
