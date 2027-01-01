module

public import HeatProof.StrongSolve

/-!
# Multiplication by bounded continuous functions of a state
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}

/-- Bounded nonnegative variable coefficient. -/
structure Coefficient (K : ℝ) where
  val : ℝ → ℝ
  cont : Continuous val
  bounds : ∀ x, val x ∈ Icc 0 K

namespace Coefficient

variable (Q : Coefficient K)

theorem mem (x c : H g) :
    MemLp (fun ξ => Q.val (x ξ) * c ξ) 2 (dx g) := by
  refine (Lp.memLp c).of_le_mul (c := K) ((Q.cont.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable x)).mul (Lp.aestronglyMeasurable c)) ?_
  filter_upwards with ξ
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Q.bounds _).1]
  exact mul_le_mul_of_nonneg_right (Q.bounds _).2 (norm_nonneg _)

def act (x c : H g) : H g := (Q.mem x c).toLp _

theorem act_ae (x c : H g) :
    ∀ᵐ ξ ∂dx g, Q.act x c ξ = Q.val (x ξ) * c ξ := (Q.mem x c).coeFn_toLp

theorem act_le (x c : H g) : ‖Q.act x c‖ ≤ K * ‖c‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Q.act_ae x c] with ξ hξ
  rw [hξ,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Q.bounds _).1]
  exact mul_le_mul_of_nonneg_right (Q.bounds _).2 (norm_nonneg _)

theorem act_sub (x c d : H g) : Q.act x c - Q.act x d = Q.act x (c-d) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Q.act x c) (Q.act x d), Q.act_ae x c, Q.act_ae x d,
    Q.act_ae x (c-d), Lp.coeFn_sub c d] with ξ h1 h2 h3 h4 h5
  simp only [h1,h2,h3,h4,h5,Pi.sub_apply,mul_sub]

theorem act_fixed (c : H g) : Continuous (fun x => Q.act x c) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_of_subseq_tendsto
  intro X hX
  obtain ⟨σ,_,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp hX).exists_seq_tendsto_ae
  refine ⟨σ,?_⟩
  let b n := Q.act (X (σ n)) c - Q.act x c
  have hb (n) : ∀ᵐ ξ ∂dx g, b n ξ = (Q.val (X (σ n) ξ) - Q.val (x ξ)) * c ξ := by
    filter_upwards [Lp.coeFn_sub (Q.act (X (σ n)) c) (Q.act x c),
      Q.act_ae (X (σ n)) c,Q.act_ae x c] with ξ h₁ h₂ h₃
    rw [show b n ξ = _ from h₁, Pi.sub_apply,h₂,h₃,sub_mul]
  have hl : Tendsto (fun n => ∫ ξ, ‖b n ξ‖^2 ∂dx g) atTop (𝓝 0) := by
    rw [← integral_zero (μ := dx g) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun ξ => K^2 * ‖c ξ‖^2)
      (fun n => (norm_sq_integrable (Lp.memLp (b n))).aestronglyMeasurable)
      ((norm_sq_integrable (Lp.memLp c)).const_mul _) (fun n => ?_) ?_
    · filter_upwards [hb n] with ξ hξ
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hξ,norm_mul,mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (sq_nonneg _)
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith only [(Q.bounds (X (σ n) ξ)).1,(Q.bounds (X (σ n) ξ)).2,
        (Q.bounds (x ξ)).1,(Q.bounds (x ξ)).2]
    · filter_upwards [ae_all_iff.mpr hb,hσ] with ξ hξ h
      simp only [hξ]
      simpa only [sub_self,zero_mul,norm_zero,sq,Function.comp_apply]
        using (((Q.cont.continuousAt.tendsto.comp h).sub_const (Q.val (x ξ))).mul_const
          (c ξ)).norm.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← norm_sq_L2,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hl.sqrt

theorem continuous : Continuous (fun X : H g × H g => Q.act X.1 X.2) := by
  rw [continuous_iff_continuousAt]
  intro X
  have hl : Tendsto (fun Y : H g × H g => Q.act Y.1 (Y.2-X.2)) (𝓝 X) (𝓝 0) := by
    refine squeeze_zero_norm (fun Y => Q.act_le _ _) ?_
    simpa using (((continuous_snd.tendsto X).sub_const X.2).norm.const_mul K)
  have h := hl.add (((Q.act_fixed X.2).comp continuous_fst).tendsto X)
  rw [Function.comp_apply,zero_add] at h
  exact h.congr fun Y => by simp only [Function.comp_apply,← Q.act_sub,sub_add_cancel]

def other : Coefficient K :=
  ⟨fun x => K - Q.val x,continuous_const.sub Q.cont,
    fun x => ⟨sub_nonneg.mpr (Q.bounds x).2,sub_le_self _ (Q.bounds x).1⟩⟩

end Coefficient

end HeatSelection
