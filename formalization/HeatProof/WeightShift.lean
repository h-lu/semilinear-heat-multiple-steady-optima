module

public import HeatProof.TwoPhases

/-!
# Moving the linearized equations onto a shifted line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ α : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L ε δ : ℝ}

theorem smallResidual.unshift (h₁ : smallResidual hg D σ μ s T x p v q h l) :
    smallResidual hg D 0 (Real.sqrt (2*(μ^2+σ^2))) s T x p v q h l := by
  filter_upwards [h₁] with r hr
  let W := forwardR hg D σ (x r) (p r) (v r) (h r)
  let Z := backwardR D σ (x r) (p r) (q r) (l r)
  have h₂ : forwardR hg D 0 (x r) (p r) (v r) (h r) = W - σ • x r := by
    simp only [W,forwardR,zero_smul];abel
  have h₃ : backwardR D 0 (x r) (p r) (q r) (l r) = Z + σ • p r := by
    simp only [Z,backwardR,neg_zero,zero_smul,neg_smul];abel
  rw [h₂,h₃,Real.sq_sqrt (by positivity)]
  refine (add_le_add (sub_norm_sq W _) (add_norm_sq Z _)).trans ?_
  change pairSq W Z ≤ _ at hr
  simp only [pairSq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hr ⊢
  linarith only [hr]

def expPair (α t : ℝ) (x p : H g) := Real.exp (α*t)^2 * pairSq x p

theorem smallResidual.shift (hr : smallResidual hg D 0 μ s T x p v q h l)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (ht : s ≤ T) (α : ℝ) :
    ∃ X P₀ V Q H₀ L₀ : Path g, Derivatives s T X V H₀ ∧ Derivatives s T P₀ Q L₀ ∧
      smallResidual hg D (-α) μ s T X P₀ V Q H₀ L₀ ∧
      ∀ t, pairSq (X t) (P₀ t) = expPair α t (x t) (p t) := by
  let c := fun r => Real.exp (α*r)
  let d := fun r => Real.exp (α*r)*α
  have hd : Continuous d := by unfold d;fun_prop
  have he (r : ℝ) : HasDerivAt c (d r) r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul α).exp
  refine ⟨_,_,_,_,_,_,hx.mul ht hd he,hp.mul ht hd he,?_,fun r => pairSq_smul _ _ _⟩
  filter_upwards [hr] with r hr
  have hf : d r • x r + c r • forwardR hg D (-α) (x r) (p r) (v r) (h r) =
      c r • forwardR hg D 0 (x r) (p r) (v r) (h r) := by
    simp only [forwardR,zero_smul,neg_smul,show d r = c r*α from rfl,mul_smul,
      smul_add,smul_neg,smul_sub,smul_zero]
    abel
  have hb : -(d r • p r) + c r • backwardR D (-α) (x r) (p r) (q r) (l r) =
      c r • backwardR D 0 (x r) (p r) (q r) (l r) := by
    simp only [backwardR,neg_neg,neg_zero,zero_smul,show d r = c r*α from rfl,
      mul_smul,smul_add,smul_neg,smul_sub,smul_zero]
    abel
  rw [forwardR_smul,backwardR_smul,hf,hb,pairSq_smul,pairSq_smul,mul_left_comm (μ^2)]
  exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

end HeatSelection
