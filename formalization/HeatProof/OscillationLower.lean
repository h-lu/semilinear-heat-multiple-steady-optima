module

public import HeatProof.ModulusCompare

/-!
# Sharp zero-frequency comparison for the limiting response
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}

theorem ModulusSystem.lower (he : ModulusSystem R ν Q u v w j) (hR : 0 ≤ R)
    (hq : ContinuousOn Q (Icc 0 R)) (hz : Equation 0 R z h (fun t => Q t*z t))
    (h₀ : z 0 = 0) (h₁ : h 0 = 1) :
    ∀ t ∈ Icc 0 R, w 0*z t^2 ≤ u t ∧ w 0*h t^2 ≤ w t := by
  let a := w 0
  let U t := u t-a*(z t*z t)
  let V t := v t-a*(z t*h t)
  let W t := w t-a*(h t*h t)
  have hu : Primitive 0 R U (fun t => 2*V t) := by
    refine (he.amp.sub ((hz.first.prod hz.first hR).const_mul a)).congr
      (Eventually.of_forall fun t => ?_)
    simp only [V,Pi.sub_apply]
    ring
  have hv : Primitive 0 R V (fun t => W t+Q t*U t) := by
    refine (he.slope.sub ((hz.first.prod hz.second hR).const_mul a)).congr
      (Eventually.of_forall fun t => ?_)
    simp only [W,U,Pi.sub_apply]
    ring
  have hw := he.speed.sub ((hz.second.prod hz.second hR).const_mul a)
  have hf (t) (ht : t ∈ Icc 0 R) :
      2*Q t*V t ≤ 2*(Q t*v t+j t)-a*(Q t*z t*h t+h t*(Q t*z t)) := by
    have hp := he.start.ge.trans ((he.order hR).2.2.2 (left_mem_Icc.mpr hR) ht ht.1)
    unfold V
    linarith only [hp]
  have H := order_three (w := W) hR hq he.positive hu hv hw hf
    (by simp [U,he.zero,h₀]) (by simp [V,he.flat,h₀]) (by simp [W,h₁,a])
  simpa only [W,U,a,sub_nonneg,pow_two] using H

theorem Oscillation.lower (he : Oscillation R ν Q x y v w) (hR : 0 ≤ R)
    (hq : ContinuousOn Q (Icc 0 R)) (hz : Equation 0 R z h (fun t => Q t*z t))
    (h₀ : z 0 = 0) (h₁ : h 0 = 1) :
    ∀ t ∈ Icc 0 R, (v 0^2+w 0^2)*z t^2 ≤ x t^2+y t^2 ∧
      (v 0^2+w 0^2)*h t^2 ≤ v t^2+w t^2 := by
  simpa only [sq] using (he.system hR).lower hR hq hz h₀ h₁

end HeatSelection.Cubic
