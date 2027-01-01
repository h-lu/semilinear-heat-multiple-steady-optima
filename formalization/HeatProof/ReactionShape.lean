module

public import HeatProof.CubicTheorem

/-!
# The scalar reaction in (1.9)
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def root (x : ℝ) := Real.sqrt (1+x^2)
def shape (x : ℝ) := root x - 1
def slope (x : ℝ) := x / root x
def bend (x : ℝ) := 1 / root x ^ 3

theorem root_sq (x : ℝ) : root x ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)

theorem root_ge (x : ℝ) : 1 ≤ root x :=
  Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg x])

theorem root_pos (x : ℝ) : 0 < root x := zero_lt_one.trans_le (root_ge _)

theorem root_diff : ContDiff ℝ ∞ root :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt (by intro x; simp; positivity)

theorem shape_diff : ContDiff ℝ ∞ shape := root_diff.sub contDiff_const

@[simp] theorem shape_zero : shape 0 = 0 := by simp [shape,root]
@[simp] theorem slope_zero : slope 0 = 0 := by simp [slope]
@[simp] theorem bend_zero : bend 0 = 1 := by simp [bend,root]

theorem root_deriv (x : ℝ) : HasDerivAt root (slope x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt (by dsimp; positivity)
  convert h using 1 <;> try rfl
  simp only [slope,root,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.pow_apply]
  ring

theorem shape_deriv (x : ℝ) : HasDerivAt shape (slope x) x :=
  (root_deriv x).sub_const 1

theorem slope_deriv (x : ℝ) : HasDerivAt slope (bend x) x := by
  convert (hasDerivAt_id' x).div (root_deriv x) (root_pos x).ne' using 1 <;> try rfl
  unfold bend slope
  have hr := root_pos x
  field_simp
  nlinarith only [root_sq x]

theorem slope_bound (x : ℝ) : |slope x| ≤ 1 := by
  rw [slope,abs_div,abs_of_pos (root_pos x),div_le_iff₀ (root_pos x),one_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)

theorem shape_lip : LipschitzWith 1 shape :=
  lipschitzWith_of_nnNorm_deriv_le (fun x => (shape_deriv x).differentiableAt)
    (fun x => by
      rw [(shape_deriv x).deriv]
      exact_mod_cast (show ‖slope x‖ ≤ (1:ℝ) from slope_bound x))

theorem shape_mul (x : ℝ) : shape x * (root x + 1) = x ^ 2 := by
  unfold shape
  nlinarith only [root_sq x]

theorem shape_pos {x : ℝ} (hx : x ≠ 0) : 0 < shape x := by
  have hp := shape_mul x
  exact pos_of_mul_pos_left (hp.symm ▸ sq_pos_of_ne_zero hx) (by linarith [root_pos x])

theorem shape_nonneg (x : ℝ) : 0 ≤ shape x := sub_nonneg.mpr (root_ge x)

theorem shape_sq (x : ℝ) : 2 * shape x + shape x ^ 2 = x ^ 2 := by
  unfold shape
  nlinarith only [root_sq x]

theorem shape_le (x : ℝ) : shape x ≤ |x| := by
  nlinarith only [abs_nonneg x,shape_nonneg x,shape_sq x,sq_abs x]

theorem reaction_diff (N : Space g → ℝ) (ε β Λ : ℝ) :
    ContDiff ℝ ∞ (family g N ε β Λ).f :=
  contDiff_id.add (contDiff_const.mul shape_diff)

theorem reaction_deriv (N : Space g → ℝ) (ε β Λ x : ℝ) :
    deriv (family g N ε β Λ).f x = 1 + ε*slope x :=
  ((hasDerivAt_id' x).add ((shape_deriv x).const_mul ε)).deriv

theorem reaction_second (N : Space g → ℝ) (ε β Λ x : ℝ) :
    deriv (deriv (family g N ε β Λ).f) x = ε*bend x := by
  rw [funext (reaction_deriv N ε β Λ)]
  exact (((slope_deriv x).const_mul ε).const_add 1).deriv

theorem reaction_mono (N : Space g → ℝ) (β Λ : ℝ) (he : |ε| ≤ 1) :
    Monotone (family g N ε β Λ).f := by
  apply monotone_of_deriv_nonneg ((reaction_diff N ε β Λ).differentiable (by simp))
  intro x
  rw [reaction_deriv]
  have h := mul_le_mul he (slope_bound x) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h
  linarith only [(abs_le.mp h).1]

end HeatSelection.Switch
