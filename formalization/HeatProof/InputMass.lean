module

public import HeatProof.SecantCost

/-!
# Total mass and scaled effort on the shrinking actuator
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

def mass (F : U (segment r R)) := ∫ t, read F t ∂dt (-r) r

theorem read_input (F : U (segment r R)) : MemLp (read F) 2 (dt (-r) r) :=
  (Lp.memLp F).comp_measurePreserving (axis_input_map r R)

theorem input_L1 (hr : 0 < r) (F : U (segment r R)) :
    (∫ t, |read F t| ∂dt (-r) r) ≤ amount F := by
  have h := integral_sq_le (read_input F).norm
  rw [dt_univ (neg_le_self hr.le),show r- -r = 2*r by ring] at h
  simp only [Real.norm_eq_abs,sq_abs,abs_abs] at h
  rw [← input_sq F,← amount_sq hr] at h
  exact le_of_sq_le_sq h (amount_nonneg F)

theorem mass_le (hr : 0 < r) (F : U (segment r R)) : |mass F| ≤ amount F := by
  rw [mass,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using input_L1 hr F)

def unitInput (r R : ℝ) : U (segment r R) :=
  (letI := du_finite (segment r R); memLp_const (μ := du (segment r R)) (p := 2) ((2*r)⁻¹)).toLp _

theorem unit_ae (r R : ℝ) : read (unitInput r R) =ᵐ[dt (-r) r] fun _ => (2*r)⁻¹ :=
  (axis_ae_input (r := r) (R := R) (P := fun x => unitInput r R x = (2*r)⁻¹)).mp
    (letI := du_finite (segment r R); memLp_const (μ := du (segment r R)) (p := 2) ((2*r)⁻¹)).coeFn_toLp

theorem mass_unit (hr : 0 < r) (R : ℝ) : mass (unitInput r R) = 1 := by
  rw [mass,integral_congr_ae (unit_ae r R),integral_const,dt_univ (neg_le_self hr.le),
    smul_eq_mul,show r- -r = 2*r by ring,mul_inv_cancel₀ (by positivity)]

theorem pair_unit (hr : 0 < r) (F : U (segment r R)) :
    2*r*⟪F,unitInput r R⟫_ℝ = mass F := by
  rw [L2.inner_def,← (axis_input_map r R).integral_comp axis_embedding,
    ← integral_const_mul,mass]
  apply integral_congr_ae
  filter_upwards [unit_ae r R] with t ht
  change 2*r*⟪read F t,read (unitInput r R) t⟫_ℝ = read F t
  rw [Real.inner_apply,ht,mul_comm (read F t),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem amount_unit (hr : 0 < r) (R : ℝ) : amount (unitInput r R) = 1 := by
  have h := pair_unit hr (unitInput r R)
  rw [real_inner_self_eq_norm_sq,← amount_sq hr,mass_unit hr] at h
  nlinarith [amount_nonneg (unitInput r R)]

end HeatSelection.Cubic
