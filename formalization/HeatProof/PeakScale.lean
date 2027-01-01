module

public import HeatProof.TailLimit

/-!
# Normalizing by a joint weighted maximum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

variable {α κ : ℝ} {X Y G : Path g} {hg : Allowed g}

variable {ρ θ E : ℝ}

theorem expPair_scale (α t d : ℝ) (a b : H g) :
    expPair α t (d • a) (d • b) = d^2*expPair α t a b := by
  rw [expPair,expPair,pairSq_smul,mul_left_comm]

theorem peak_scale (α : ℝ) (ht : 0 ≤ T) (hρ : 0 < ρ)
    (hy : ContinuousOn y (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (h₀ : ρ ≤ ‖y 0‖) :
    ∃ d t : ℝ, 0 < d ∧ d*ρ ≤ 1 ∧ t ∈ Icc 0 T ∧ ρ^2 ≤ expPair α t (y t) (p t) ∧
      (∀ r ∈ Icc 0 T, expPair α r ((d • y) r) ((d • p) r) ≤ 1) ∧
      expPair α t ((d • y) t) ((d • p) t) = 1 := by
  let f (t : ℝ) := expPair α t (y t) (p t)
  have hc : ContinuousOn f (Icc 0 T) :=
    (show Continuous (fun t : ℝ => Real.exp (α*t)^2) by fun_prop).continuousOn.mul
      (pairSq_cont hy hp)
  obtain ⟨t,ht',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
  have hh : ρ^2 ≤ f t := by
    refine le_trans ?_ (hmax (left_mem_Icc.mpr ht))
    simp only [f,expPair,mul_zero,Real.exp_zero,one_pow,one_mul,pairSq]
    exact (pow_le_pow_left₀ hρ.le h₀ 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hf := (sq_pos_of_pos hρ).trans_le hh
  let d := (Real.sqrt (f t))⁻¹
  have hd : 0 < d := by unfold d;positivity
  have he : d^2 * f t = 1 := by
    unfold d
    rw [inv_pow,Real.sq_sqrt hf.le,inv_mul_cancel₀ hf.ne']
  refine ⟨d,t,hd,(inv_mul_le_iff₀ (Real.sqrt_pos.mpr hf)).mpr (by
    rw [mul_one];exact Real.le_sqrt_of_sq_le hh),ht',hh,?_,?_⟩
  · intro r hr
    rw [Pi.smul_apply,Pi.smul_apply,expPair_scale]
    exact (mul_le_mul_of_nonneg_left (hmax hr) (sq_nonneg d)).trans_eq he
  rw [Pi.smul_apply,Pi.smul_apply,expPair_scale]
  exact he

theorem gradient_scale (hd : 0 ≤ d) (hρ : d*ρ ≤ 1) (hθ : 0 ≤ θ)
    (hr : 0 ≤ ρ) (hc : C ≤ θ*ρ^2) : d^2*C ≤ θ := by
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg d)).trans ?_
  rw [mul_left_comm,← mul_pow]
  exact mul_le_of_le_one_right hθ (pow_le_one₀ (mul_nonneg hd hr) hρ)

theorem return_scale (a : H g) (hd : 0 ≤ d) (hρ : d*ρ ≤ 1) (hθ : 0 ≤ θ)
    (hr : dist x b ≤ θ*ρ) : dist (d • (x-a)) (d • (b-a)) ≤ θ := by
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hd,
    ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hr hd).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hθ hρ

end HeatSelection
