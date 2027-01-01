module

public import HeatProof.Parseval

/-!
# Product rule on the strong heat graph and endpoint cancellation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {s T ν : ℝ} {φ ψ : ℝ → ℝ} {y v h : Path g}

theorem time_test (hc : Continuous ψ) (hd : ∀ t, HasDerivAt φ (ψ t) t) (x : H g) :
    Primitive s T (fun t => φ t • x) (fun t => ψ t • x) := by
  refine ⟨(dt_memLp (hc.smul continuous_const).continuousOn 2).integrable
    (by norm_num),fun t ht => ?_⟩
  rw [integral_smul_const,dt_integral ht.1,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) (hc.intervalIntegrable _ _),sub_smul]
  abel

theorem Derivatives.product_integral (hy : Derivatives s T y v h) (ht : s ≤ T)
    (hc : Continuous ψ) (hd : ∀ t, HasDerivAt φ (ψ t) t) :
    (∫ t, ψ t • y t + φ t • v t ∂dt s T) = φ T • y T - φ s • y s := by
  have hf := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : Integrable (fun t => ψ t • y t + φ t • v t) (dt s T) := (moment_int hc (dt_memLp (hy.primitive.continuous ht) 2)).add (moment_int hf hy.1)
  apply ext_inner_right ℝ
  intro x
  rw [real_inner_comm x,← integral_inner hi,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    ← real_inner_smul_right,← real_inner_smul_right,
    ← hy.primitive.inner_integral (time_test hc hd x) ht]
  simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,real_inner_comm _ x]

theorem Derivatives.mul (hy : Derivatives s T y v h) (ht : s ≤ T)
    (hc : Continuous ψ) (hd : ∀ t, HasDerivAt φ (ψ t) t) :
    Derivatives s T (fun t => φ t • y t) (fun t => ψ t • y t + φ t • v t)
      (fun t => φ t • h t) := by
  have hf := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine ⟨(time_smul hc (dt_memLp (hy.primitive.continuous ht) 2)).add
    (time_smul hf hy.1),time_smul hf hy.2.1,fun t h' => ?_,?_⟩
  · rw [(hy.restrict le_rfl h'.2).product_integral h'.1 hc hd]
    abel
  filter_upwards [hy.2.2.2] with t h using h.smul _

theorem Derivatives.moment (hy : Derivatives s T y v h) (hg : Allowed g) (hc : Continuous φ) :
    Dirichlet (moment s T φ y) (moment s T φ h) := by
  have he : y =ᵐ[dt s T] fun t => (-poisson hg) (h t) := by
    filter_upwards [hy.2.2.2] with t ht
    rw [neg_apply,← map_neg,ht.inverse hg]
  rw [moment_congr φ he,moment_clm hc hy.2.1,neg_apply,← map_neg]
  simpa using poisson_spec hg (-HeatSelection.moment s T φ h)

end HeatSelection
