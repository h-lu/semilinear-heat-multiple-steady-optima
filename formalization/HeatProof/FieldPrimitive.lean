module

public import HeatProof.FieldLimit

/-!
# Limits of twice integrated exterior equations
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

theorem FieldLimit.integral (hu : FieldLimit a b U₁ u) (hs : a ≤ s) (ht : t ≤ b) :
    Tendsto (fun n => ∫ x, U₁ n x ∂dt s t) atTop (𝓝 (∫ x, u x ∂dt s t)) := by
  obtain ⟨C,_,h⟩ := hu.bound
  have hm := dt_mono hs ht
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((dt_cont_int (hu.regular n)).mono_measure hm).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_mono hm (dt_ae_closed a b)] with x hx
    rw [Real.norm_eq_abs]
    exact h n x hx
  filter_upwards [ae_mono hm (dt_ae_closed a b)] with x hx using hu.atPoint _ hx

def acc (u : ℝ → ℝ) (t : ℝ) := ∫ x, u x ∂dt 0 t

theorem acc_first (hu : ContinuousOn u (Icc 0 R)) : Primitive 0 R (acc u) u := by
  unfold acc
  simpa only [zero_add] using Primitive.integral (dt_cont_int hu) 0

@[simp] theorem acc_zero (u : ℝ → ℝ) : acc u 0 = 0 := by simp [acc,dt]

theorem FieldLimit.accumulate (hu : FieldLimit 0 R U₁ u) (hR : 0 ≤ R) :
    FieldLimit 0 R (fun n => acc (U₁ n)) (acc u) := by
  obtain ⟨C,hC,h⟩ := hu.bound
  refine ⟨fun n => (acc_first (hu.regular n)).continuous hR,(acc_first hu.cont).continuous hR,
    ⟨R*C,by positivity,fun n t ht => ?_⟩,fun _ ht => hu.integral le_rfl ht.2⟩
  rw [acc,← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le (μ := dt 0 t) (f := U₁ n) (integrable_const C) (by
    filter_upwards [dt_ae_closed 0 t] with x hx
    rw [Real.norm_eq_abs]
    exact h _ _ ⟨hx.1,hx.2.trans ht.2⟩)
  rw [integral_const,dt_univ ht.1,sub_zero,smul_eq_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right ht.2 hC)

theorem Equation.formula (he : Equation 0 d u v f) (hf : ContinuousOn f (Icc 0 d))
    (ht : t ∈ Icc 0 d) :
    u t = u 0 + (t*v 0 + acc (acc f) t) := by
  have hi := (dt_cont_int ((acc_first hf).continuous (ht.1.trans ht.2))).mono_measure
    (dt_mono le_rfl ht.2)
  rw [he.first.2 _ ht]
  have eq : v =ᵐ[dt 0 t] fun x => v 0 + acc f x := by
    filter_upwards [dt_ae_closed 0 t] with x hx
    exact he.second.2 _ ⟨hx.1,hx.2.trans ht.2⟩
  rw [integral_congr_ae eq,integral_add (integrable_const _) hi,integral_const,
    dt_univ ht.1,smul_eq_mul,sub_zero]
  rfl

end HeatSelection.Cubic
