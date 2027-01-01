module

public import HeatProof.Linearized

/-!
# Exact correspondence of the complex resolvent and its real equations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}

/-- The pair of real equations for the resolvent at positive imaginary shift. -/
def Harmonic (D : Linearized P a p) (ν : ℝ) (f j x y : H g) : Prop :=
  Dirichlet x (D.Q x - ν • y - f) ∧ Dirichlet y (D.Q y + ν • x - j)

theorem inject_combine (hg : Allowed g) (u v : U g) :
    ⇑(combine (inject hg u) (inject hg v)) =ᵐ[dx g]
      (actuator g).indicator (⇑(combine u v)) := by
  have he : ∀ᵐ ξ ∂(dx g).restrict (actuator g), combine u v ξ =
      (u ξ : ℂ) + Complex.I * v ξ := by rw [actuator_restrict hg];exact combine_ae u v
  rw [ae_restrict_iff' (actuator_measurable g)] at he
  filter_upwards [he,combine_ae (inject hg u) (inject hg v),inject_ae hg u,inject_ae hg v]
    with ξ h₁ h₂ h₃ h₄
  by_cases hi : ξ ∈ actuator g
  · simp only [h₂,h₃,h₄,indicator_of_mem hi,h₁ hi]
  simp [h₂,h₃,h₄,hi]

theorem Linearized.harmonic_ae (D : Linearized P a p) (ν : ℝ) (x y f j : H g) :
    ∀ᵐ ξ ∂dx g, -(combine (D.Q x - ν • y - f) (D.Q y + ν • x - j)) ξ +
        (Complex.ofReal (deriv P.f (a ξ)) + Complex.I * (ν : ℂ)) * combine x y ξ =
        combine f j ξ := by
  filter_upwards [combine_ae (D.Q x - ν • y - f) (D.Q y + ν • x - j),
    combine_ae x y,combine_ae f j,D.potential x,D.potential y,
    Lp.coeFn_sub (D.Q x - ν • y) f,Lp.coeFn_sub (D.Q x) (ν • y),Lp.coeFn_smul ν y,
    Lp.coeFn_sub (D.Q y + ν • x) j,Lp.coeFn_add (D.Q y) (ν • x),Lp.coeFn_smul ν x] with
    ξ h₁ h₂ h₃ hx hy hr h₄ h₅ hi h₆ h₇
  simp only [h₁,h₂,h₃,hr,h₄,h₅,hi,h₆,h₇,hx,hy,Pi.sub_apply,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  apply Complex.ext <;> simp

theorem harmonic_iff (D : Linearized P a p) (hg : Allowed g) :
    Harmonic D ν (inject hg u) (inject hg v) x y ↔
    Resolvent P a ν (combine u v) (combine x y) := by
  have he := D.harmonic_ae ν x y (inject hg u) (inject hg v)
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨_,hx.combine hy,EventuallyEq.trans he (inject_combine hg u v)⟩
  rintro ⟨h,hd,hh⟩
  have h₀ : h = combine (D.Q x - ν • y - inject hg u) (D.Q y + ν • x - inject hg v) := by
    apply Lp.ext
    filter_upwards [hh,he,inject_combine hg u v] with ξ h₁ h₂ h₃
    exact neg_injective (add_right_cancel (h₁.trans (h₂.trans h₃).symm))
  rw [h₀] at hd
  exact ⟨by simpa using hd.re,by simpa using hd.im⟩

end HeatSelection
