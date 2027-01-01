module

public import HeatProof.LineBounds

/-!
# Real and imaginary identities for interval frequency responses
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

structure Wave (G I : U (segment r R)) (ν : ℝ) (Q x y v w : ℝ → ℝ) : Prop where
  real : Line G x v (fun t => Q t*x t-ν*y t)
  imag : Line I y w (fun t => Q t*y t+ν*x t)
  positive : ∀ t ∈ Icc (-R) R, 0 ≤ Q t

theorem Wave.gradient (he : Wave G I ν Q x y v w) :
    grad R v + grad R w ≤ 2*R*(amount G+amount I)^2 := by
  have hv := grad_nonneg R v
  have hw := grad_nonneg R w
  apply grad_cut he.real.positive (add_nonneg hv hw)
  have hn := integral_nonneg_of_ae (μ := dt (-R) R)
    (f := fun t => x t*(Q t*x t-ν*y t)+y t*(Q t*y t+ν*x t)) (by
      filter_upwards [dt_ae_closed (-R) R] with t ht
      change 0 ≤ _ + _
      rw [show x t*(Q t*x t-ν*y t)+y t*(Q t*y t+ν*x t) =
        Q t*(x t^2+y t^2) by ring]
      exact mul_nonneg (he.positive _ ht) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  erw [integral_add (dt_cont_int (he.real.continuous.mul he.real.regular))
    (dt_cont_int (he.imag.continuous.mul he.imag.regular))] at hn
  simp only [Pi.mul_apply] at hn
  have ha := (le_abs_self _).trans (he.real.work
    (fun _ ht => he.real.spread (le_add_of_nonneg_right hw) ht) (Real.sqrt_nonneg _))
  have hb := (le_abs_self _).trans (he.imag.work
    (fun _ ht => he.imag.spread (le_add_of_nonneg_left hv) ht) (Real.sqrt_nonneg _))
  linarith only [ha,hb,he.real.energy,he.imag.energy,hn]

theorem Wave.cross (he : Wave G I ν Q x y v w) :
    ν*(∫ t, (x t^2+y t^2) ∂dt (-R) R) =
    (∫ t, x t*applied I t ∂dt (-R) R)-(∫ t, y t*applied G t ∂dt (-R) R) := by
  have h := he.real.toEnds.symm he.imag.toEnds he.real.positive.le
  simp only [mul_comm (_-_) (y _)] at h
  rw [he.imag.test he.real.continuous,he.real.test he.imag.continuous] at h
  have hj : ν*(∫ t, (x t^2+y t^2) ∂dt (-R) R) =
      (∫ t, x t*(Q t*y t+ν*x t) ∂dt (-R) R)-(∫ t, y t*(Q t*x t-ν*y t) ∂dt (-R) R) := by
    erw [← integral_const_mul,← integral_sub (dt_cont_int
      (he.real.continuous.mul he.imag.regular)) (dt_cont_int
      (he.imag.continuous.mul he.real.regular))]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by simp only [Pi.mul_apply]; ring
  linarith only [h,hj]

end HeatSelection.Cubic
