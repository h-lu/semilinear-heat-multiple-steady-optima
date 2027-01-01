module

public import HeatProof.MatchedGap

/-!
# The nonzero limiting profile excludes a failed frequency or secant inequality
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
variable {p₁ p₂ w₁ w₂ : ℝ → ℝ}

theorem Matched.second_bound (he : Matched R θ u v) (hR : 0 < R)
    (hj : Equation 0 R j h (fun t => 3*u t^2*j t+6*u t*(x t^2+y t^2)))
    (hj₀ : j 0 = 0) (hh : h R = 0)
    (hl : ∀ t ∈ Icc 0 R, a*jac u v t^2 ≤ x t^2+y t^2) :
    h 0*jacSlope u v R+a*jacTwoSlope u v R ≤ 0 := by
  have hb := he.initial
  have h₁ := (he.jacobi hR.le).scale (h 0)
  have h₂ := (he.jacobi_two hR.le hb).scale a
  have h₃ := (hj.sub h₁).sub h₂
  have hc : ContinuousOn (fun t => 3*u t^2) (Icc 0 R) :=
    continuousOn_const.mul ((he.cont hR.le).pow 2)
  have h₄ := h₃.compare (by simp [he.jac_zero,he.jacTwo_zero,hj₀])
    (by simp [jacSlope_zero u hb,jacTwoSlope_zero]) hc (by
      filter_upwards [dt_ae_closed 0 R] with t ht
      have hp := (mul_nonneg hb.le ht.1).trans (he.lower hb.le ht)
      refine ⟨by positivity,?_⟩
      linarith only [mul_le_mul_of_nonneg_left (hl t ht) hp])
  have h₅ := (h₄ R (right_mem_Icc.mpr hR.le)).2
  rw [hh] at h₅
  linarith only [h₅]

theorem Matched.response (he : Matched R θ u v) (hR : 0 < R)
    (ho : Oscillation R ν (fun t => 3*u t^2) x y w₁ w₂)
    (hm : 4*(w₁ R^2+w₂ R^2) ≤ 1)
    (hj : Equation 0 R j h (fun t => 3*u t^2*j t+6*u t*(x t^2+y t^2)))
    (hj₀ : j 0 = 0) (hh : h R = 0) :
    θ*(3*v 0^2*h 0+6*v 0*(w₁ 0^2+w₂ 0^2)) < 1 := by
  have hl := ho.lower hR.le (continuousOn_const.mul ((he.cont hR.le).pow 2))
    (he.jacobi hR.le) he.jac_zero (jacSlope_zero _ he.initial)
  exact he.strict hR (by positivity)
    ((mul_le_mul_of_nonneg_left (hl _ (right_mem_Icc.mpr hR.le)).2 (by norm_num)).trans hm)
    (he.second_bound hR hj hj₀ hh (fun t ht => (hl t ht).1))

end HeatSelection.Cubic
