module

public import HeatProof.WaveSymmetry

/-!
# Compact limits at diverging temporal frequency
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
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}
variable {i : Side} {d₁ d₂ : Side → ℝ → ℝ} {g₁ g₂ : ℕ → ℝ → ℝ}
variable {G₁ G₂ : ∀ n, U (segment (ρ n) R)} {QQ : ℕ → ℝ → ℝ}

theorem Wave.cross_bound (he : Wave G I ν Q x y v w) (h : amount G+amount I ≤ 2) :
    |ν| *(∫ t, x t^2+y t^2 ∂dt (-R) R) ≤ 2*R*2*2 := by
  have hR := he.real.positive
  have hb := he.fields h
  have ha := he.real.work hb.2.sup (by positivity)
  have hj := he.imag.work hb.1.sup (by positivity)
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg ν)).trans ?_
  rw [← abs_mul,he.cross]
  exact (abs_sub _ _).trans ((add_le_add hj ha).trans (by
    rw [← mul_add,add_comm (amount I)]
    exact mul_le_mul_of_nonneg_left h (by positivity)))

theorem Wave.escape (hν : Tendsto (fun n => |τ n|) atTop atTop)
    (he : ∀ n, Wave (G₁ n) (G₂ n) (τ n) (QQ n) (U₁ n) (U₂ n) (V₁ n) (V₂ n))
    (hb : ∀ n, amount (G₁ n)+amount (G₂ n) ≤ 2)
    (hx : FieldLimit (-R) R U₁ x) (hy : FieldLimit (-R) R U₂ y) :
    ∀ t ∈ Icc (-R) R, x t = 0 ∧ y t = 0 := by
  have hR := (he 0).real.positive
  have hu := (hx.pow 2).add (hy.pow 2)
  have hl : Tendsto (fun n => ∫ t, U₁ n t^2+U₂ n t^2 ∂dt (-R) R) atTop (𝓝 0) := by
    have hi : Tendsto (fun n => 2*R*2*2/|τ n|) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hν
    refine squeeze_zero' (Eventually.of_forall fun n =>
      integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_ hi
    filter_upwards [hν.eventually (eventually_gt_atTop 0)] with n hn
    rw [le_div_iff₀ hn,mul_comm]
    exact (he n).cross_bound (hb n)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)) (dt_cont_int hu.cont)).mp
    (tendsto_nhds_unique (hu.integral le_rfl le_rfl) hl)
  have hh := Measure.eqOn_of_ae_eq hz hu.cont continuousOn_const
    (closure_interior_Icc (show -R ≠ R by linarith)).symm.subset
  intro t ht
  have h := hh ht
  change x t^2+y t^2 = 0 at h
  constructor <;> nlinarith [sq_nonneg (x t),sq_nonneg (y t)]

end HeatSelection.Cubic
