module

public import HeatProof.PositiveSquare

/-!
# A ground state inequality from the positive Dirichlet resolvents
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Picone
variable {f h x y A P : H g} {t : ℝ} {hg : Allowed g} {ht : 0 < t}


variable {b : Space g → ℝ} {F : H g →L[ℝ] H g} {k : H g}

theorem approx (hg : Allowed g) (ht : 0 < t) (hA : Positive A) (hP : Positive P)
    (hF : ActsAs F b) :
    ⟪F (F A),t⁻¹ • (P-J hg ht P)⟫_ℝ + ⟪F (F P),t⁻¹ • (A-J hg ht A)⟫_ℝ ≤
    2*⟪F P,t⁻¹ • (F A-J hg ht (F A))⟫_ℝ := by
  have h : 0 ≤ ⟪P,J hg ht (F (F A)) - (2:ℝ) • F (J hg ht (F A)) + F (F (J hg ht A))⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hP,quadratic_pos hg ht hA hF] with ξ ha hb
    rw [Real.inner_apply]
    exact mul_nonneg ha hb
  rw [inner_add_right,inner_sub_right,real_inner_smul_right,← J_symm,
    ← hF.symm P (J hg ht (F A)),← hF.symm P (F (J hg ht A)),
    ← hF.symm (F P) (J hg ht A),real_inner_comm (F (F A))] at h
  simp only [real_inner_smul_right,inner_sub_right]
  have e₁ := hF.symm (F A) P
  have e₂ := hF.symm (F P) A
  rw [real_inner_comm (F P) (F A)] at e₁
  linarith only [mul_nonneg (inv_pos.mpr ht).le h,congrArg (t⁻¹ * ·) e₁,congrArg (t⁻¹ * ·) e₂]

theorem graph (hg : Allowed g) (hA : Positive A) (hP : Positive P) (hF : ActsAs F b)
    (hd : Dirichlet A (A-f)) (he : Dirichlet P (P-h)) (hy : Dirichlet (F A) (F A-k)) :
    ⟪F (F A),h⟫_ℝ + ⟪F (F P),f⟫_ℝ ≤ 2*⟪F P,k⟫_ℝ := by
  have conv (x a : H g) : Tendsto (fun n => ⟪a,J hg (step_pos n) x⟫_ℝ) atTop
      (𝓝 ⟪a,x⟫_ℝ) := tendsto_const_nhds.inner (J_limit hg x)
  have ht : ⟪F (F A),h-P⟫_ℝ + ⟪F (F P),f-A⟫_ℝ ≤ 2*⟪F P,k-F A⟫_ℝ := by
    apply le_of_tendsto_of_tendsto' ((conv _ _).add (conv _ _)) ((conv _ _).const_mul 2)
    intro n
    rw [← J_derivative hg (step_pos n) (show Dirichlet P (-(h-P)) by rwa [neg_sub]),
      ← J_derivative hg (step_pos n) (show Dirichlet A (-(f-A)) by rwa [neg_sub]),
      ← J_derivative hg (step_pos n) (show Dirichlet (F A) (-(k-F A)) by rwa [neg_sub])]
    exact approx hg (step_pos n) hA hP hF
  simp only [inner_sub_right] at ht
  rw [hF.symm (F A) P,hF.symm (F P) A,real_inner_comm (F P) (F A)] at ht
  linarith only [ht]

end Picone
end HeatSelection.Switch
