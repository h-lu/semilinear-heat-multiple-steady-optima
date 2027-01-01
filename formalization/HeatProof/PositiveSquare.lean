module

public import HeatProof.ResolventGradient

/-!
# Positivity of the square transported by the Dirichlet resolvent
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


variable {b : Space g → ℝ} {F : H g →L[ℝ] H g}

theorem square_pos (hp : Positive A) (hF : ActsAs F b) (r : ℝ) :
    Positive (F (F A) - (2*r) • F A - (-(r^2)) • A) := by
  filter_upwards [hp,hF (F A),hF A,Lp.coeFn_sub (F (F A) - (2*r) • F A) (-(r^2) • A),
    Lp.coeFn_sub (F (F A)) ((2*r) • F A),Lp.coeFn_smul (2*r) (F A),
    Lp.coeFn_smul (-(r^2)) A] with ξ ha h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₃,h₄,h₅,h₆,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h₁,h₂]
  linarith only [mul_nonneg (sq_nonneg (b ξ-r)) ha]

theorem transported (hg : Allowed g) (ht : 0 < t) (hp : Positive A) (hF : ActsAs F b) (r : ℝ) :
    ∀ᵐ ξ ∂dx g, 0 ≤ J hg ht (F (F A)) ξ - (2*r)*J hg ht (F A) ξ + r^2*J hg ht A ξ := by
  have h := J_pos hg ht (square_pos hp hF r)
  rw [J_sub,J_sub,J_smul,J_smul] at h
  filter_upwards [h,Lp.coeFn_sub (J hg ht (F (F A)) - (2*r) • J hg ht (F A))
    (-(r^2) • J hg ht A),Lp.coeFn_sub (J hg ht (F (F A))) ((2*r) • J hg ht (F A)),
    Lp.coeFn_smul (2*r) (J hg ht (F A)),Lp.coeFn_smul (-(r^2)) (J hg ht A)]
    with ξ ha h₁ h₂ h₃ h₄
  simpa only [h₁,h₂,h₃,h₄,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_neg_eq_add] using ha

theorem quadratic_pos (hg : Allowed g) (ht : 0 < t) (hp : Positive A) (hF : ActsAs F b) :
    Positive (J hg ht (F (F A)) - (2:ℝ) • F (J hg ht (F A)) + F (F (J hg ht A))) := by
  filter_upwards [ae_all_iff.mpr fun r : ℚ => transported hg ht hp hF r,
    Lp.coeFn_add (J hg ht (F (F A)) - (2:ℝ) • F (J hg ht (F A))) (F (F (J hg ht A))),
    Lp.coeFn_sub (J hg ht (F (F A))) ((2:ℝ) • F (J hg ht (F A))),
    Lp.coeFn_smul (2:ℝ) (F (J hg ht (F A))),hF (J hg ht (F A)),hF (F (J hg ht A)),hF (J hg ht A)]
    with ξ h h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  obtain ⟨s,hs,he⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (b ξ))
  have ht' : Tendsto (fun n => J hg ht (F (F A)) ξ -
      (2*s n)*J hg ht (F A) ξ + (s n)^2*J hg ht A ξ) atTop
      (𝓝 (J hg ht (F (F A)) ξ - (2*b ξ)*J hg ht (F A) ξ + (b ξ)^2*J hg ht A ξ)) :=
    (((he.const_mul 2).mul_const _).const_sub _).add ((he.pow 2).mul_const _)
  have hl := ge_of_tendsto ht' (Eventually.of_forall fun n => by
    obtain ⟨r,hr⟩ := hs n
    rw [← hr]
    exact h r)
  linarith only [hl]

end Picone
end HeatSelection.Switch
