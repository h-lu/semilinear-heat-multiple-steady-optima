module

public import HeatProof.ComplexField

/-!
# Spatial multiplication operators on the reviewed L² space
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}

def ActsAs (L : H g →L[ℝ] H g) (b : Space g → ℝ) : Prop :=
  ∀ x : H g, ∀ᵐ ξ ∂dx g, L x ξ = b ξ * x ξ

theorem multiply_exists {b : Space g → ℝ}
    (hm : AEStronglyMeasurable b (dx g)) (hb : ∀ᵐ ξ ∂dx g, |b ξ| ≤ K) :
    ∃ L : H g →L[ℝ] H g, ActsAs L b := by
  have hi (x : H g) : MemLp (fun ξ => b ξ * x ξ) 2 (dx g) := by
    refine (Lp.memLp x).of_le_mul (c := K) (hm.mul (Lp.aestronglyMeasurable x)) ?_
    filter_upwards [hb] with ξ h
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  let L : H g →ₗ[ℝ] H g :=
    { toFun := fun x => (hi x).toLp _
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [(hi (x+y)).coeFn_toLp,(hi x).coeFn_toLp,(hi y).coeFn_toLp,
          Lp.coeFn_add x y,Lp.coeFn_add ((hi x).toLp _) ((hi y).toLp _)] with ξ h₁ h₂ h₃ h₄ h₅
        simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,mul_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [(hi (c • x)).coeFn_toLp,(hi x).coeFn_toLp,
          Lp.coeFn_smul c x,Lp.coeFn_smul c ((hi x).toLp _)] with ξ h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply,h₁,h₂,h₃,h₄,Pi.smul_apply,smul_eq_mul]
        ring }
  have h (x : H g) : ‖L x‖ ≤ K*‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(hi x).coeFn_toLp,hb] with ξ hx hb'
    rw [show L x ξ = _ from hx,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb' (norm_nonneg _)
  exact ⟨L.mkContinuous K h,fun x => (hi x).coeFn_toLp⟩

namespace ActsAs
variable {D : H g →L[ℝ] H g} {m₀ : Space g → ℝ}

theorem symm (hD : ActsAs D m₀) (x y : H g) : ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hD x,hD y] with ξ hx hy
  rw [Real.inner_apply,Real.inner_apply,hx,hy]
  ring

theorem energy (hD : ActsAs D m₀) (x y : H g) :
    Integrable (fun ξ => m₀ ξ * ‖combine x y ξ‖^2) (dx g) ∧
      (∫ ξ, m₀ ξ * ‖combine x y ξ‖^2 ∂dx g) = ⟪x,D x⟫_ℝ + ⟪y,D y⟫_ℝ := by
  have he : (fun ξ => m₀ ξ * ‖combine x y ξ‖^2) =ᵐ[dx g]
      (fun ξ => ⟪x ξ,D x ξ⟫_ℝ + ⟪y ξ,D y ξ⟫_ℝ) := by
    filter_upwards [hD x,hD y,combine_norm_ae x y] with ξ hx hy hh
    rw [hh,Real.inner_apply,Real.inner_apply,hx,hy,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    ring
  have h₁ := L2.integrable_inner (𝕜 := ℝ) x (D x)
  have h₂ := L2.integrable_inner (𝕜 := ℝ) y (D y)
  refine ⟨(h₁.add h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add h₁ h₂,L2.inner_def,L2.inner_def]

end ActsAs

end HeatSelection
