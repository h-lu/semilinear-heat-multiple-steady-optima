module

public import HeatProof.ActuatorResponse

/-!
# The positive weight in the loss of coercivity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


/-- Exactly the fixed geometry and prescribed bump data of Theorem 1.3. -/
structure Datum (g : Geometry) where
  hg : Allowed g
  N : Space g → ℝ
  test : Test (annulus g) N
  pos : ∀ ξ, 0 ≤ N ξ
  nz : N ≠ 0

namespace Datum
variable (D : Datum g)

def mulN : H g →L[ℝ] H g := Carleman.times D.test.1.continuous

theorem mulN_ae : ActsAs D.mulN D.N := Carleman.times_ae _

def moment (x : H g) : ℝ := ⟪x,D.mulN x⟫_ℝ

theorem cont_moment : Continuous D.moment :=
  continuous_id.inner D.mulN.continuous

theorem moment_smul (c : ℝ) (x : H g) : D.moment (c • x) = c^2 * D.moment x := by
  rw [moment,map_smul,real_inner_smul_left,real_inner_smul_right,moment,sq,mul_assoc]

theorem moment_nonneg (x : H g) : 0 ≤ D.moment x := by
  rw [moment,L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [D.mulN_ae x] with ξ he
  rw [Real.inner_apply,he,mul_left_comm,← sq]
  exact mul_nonneg (D.pos _) (sq_nonneg _)

theorem moment_bound (x : H g) : D.moment x ≤ ‖D.mulN‖ * ‖x‖^2 := by
  refine ((le_abs_self _).trans (abs_real_inner_le_norm x (D.mulN x))).trans ?_
  rw [sq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (D.mulN.le_opNorm x) (norm_nonneg _)

theorem not_zero : ¬ D.N =ᵐ[dx g] 0 := by
  intro he
  have h := Measure.eqOn_of_ae_eq he D.test.1.continuous.continuousOn continuousOn_const
    (by rw [(domain_open g).interior_eq]; exact subset_closure)
  apply D.nz
  ext x
  by_cases hx : x ∈ domain g
  · exact h hx
  exact D.test.vanish fun a => hx a.1

theorem weighted_pos {x y : H g} (hx : ∀ᵐ ξ ∂dx g, 0 < x ξ)
    (hy : ∀ᵐ ξ ∂dx g, 0 < y ξ) : 0 < ⟪x,D.mulN y⟫_ℝ := by
  rw [L2.inner_def]
  have hp : 0 ≤ᵐ[dx g] fun ξ => ⟪x ξ,D.mulN y ξ⟫_ℝ := by
    filter_upwards [hx,hy,D.mulN_ae y] with ξ ha hb he
    rw [Real.inner_apply,he]
    exact mul_nonneg ha.le (mul_nonneg (D.pos _) hb.le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) fun hz => D.not_zero ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae hp (L2.integrable_inner _ _)).mp hz.symm
  filter_upwards [he,hx,hy,D.mulN_ae y] with ξ h ha hb he
  rw [Real.inner_apply,he,Pi.zero_apply] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha.ne')).resolve_right hb.ne'

theorem weighted_input {u v : U g} (hu : ∀ᵐ ξ ∂du g, 0 ≤ u ξ) (h₁ : u ≠ 0)
    (hv : ∀ᵐ ξ ∂du g, 0 ≤ v ξ) (h₂ : v ≠ 0) :
    0 < ⟪transfer D.hg u,D.mulN (transfer D.hg v)⟫_ℝ :=
  D.weighted_pos (transfer_pos D.hg hu h₁) (transfer_pos D.hg hv h₂)

end Datum
end HeatSelection.Switch
