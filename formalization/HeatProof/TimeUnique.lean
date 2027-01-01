module

public import HeatProof.TimeWeight

/-!
# Forward uniqueness for a coupled state and adjoint with both initial values fixed
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b : H g} {s T t ν σ : ℝ} {x p v q h l F G : Path g}
    {D : Linearized P a b} {hg : Allowed g} {hp : Model P}
variable {C μ R M K B L : ℝ}

theorem dt_cont_int {E : ℝ → ℝ} (h : ContinuousOn E (Icc s T)) : Integrable E (dt s T) :=
  (dt_memLp h 2).integrable (by norm_num)

namespace EndWeight

theorem factor_int (τ : ℝ) (hx : ContinuousOn x (Icc s T)) :
    Integrable (fun t => factor τ T t * ‖x t‖^2) (dt s T) :=
  dt_cont_int ((show Continuous (factor τ T) by unfold factor;fun_prop).continuousOn.mul
    (hx.norm.pow 2))

theorem val_int (τ : ℝ) (hx : MemLp x 2 (dt s T)) :
    Integrable (fun t => val τ T t ^ 2 * ‖x t‖^2) (dt s T) := by
  simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using
    norm_sq_integrable (time_smul (show Continuous (val τ T) by unfold val;fun_prop) hx)

theorem pair (hf : PairForces s T x p v q h l L) (hg : Allowed g)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (ht : s ≤ T)
    (h₁ : x s = 0) (h₂ : p s = 0) (τ : ℝ) :
    (∫ t, (factor τ T t - val τ T t ^ 2 * L)*pairSq (x t) (p t) ∂dt s T) ≤ 0 := by
  have ha := estimate hx hg ht h₁ τ (-1)
  have hb := estimate hp hg ht h₂ τ 1
  simp only [neg_one_smul,one_smul,← sub_eq_add_neg] at ha hb
  have he := pairSq_cont (hx.primitive.continuous ht) (hp.primitive.continuous ht)
  have hc : Continuous (val τ T) := by unfold val;fun_prop
  have h₄ : Integrable (fun t => val τ T t ^ 2 * L * pairSq (x t) (p t)) (dt s T) := by
    exact dt_cont_int ((((hc.pow 2).mul continuous_const).continuousOn).mul he)
  have h₅ : Integrable (fun t => factor τ T t * pairSq (x t) (p t)) (dt s T) :=
    dt_cont_int ((show Continuous (factor τ T) by unfold factor;fun_prop).continuousOn.mul he)
  simp only [sub_mul]
  rw [integral_sub h₅ h₄,sub_nonpos]
  unfold pairSq
  simp only [mul_add]
  rw [integral_add (factor_int _ (hx.primitive.continuous ht))
    (factor_int _ (hp.primitive.continuous ht))]
  refine (add_le_add ha hb).trans ?_
  rw [← integral_add (val_int τ (show MemLp (fun t => v t-h t) 2 (dt s T) from hx.1.sub hx.2.1))
    (val_int τ (show MemLp (fun t => q t+l t) 2 (dt s T) from hp.1.add hp.2.1))]
  simp only [← mul_add]
  refine integral_mono_ae ?_ h₄ ?_
  · simp only [mul_add]
    exact (val_int τ (show MemLp (fun t => v t-h t) 2 (dt s T) from hx.1.sub hx.2.1)).add
      (val_int τ (show MemLp (fun t => q t+l t) 2 (dt s T) from hp.1.add hp.2.1))
  filter_upwards [hf] with t h'
  rw [show -q t - l t = -(q t+l t) by abel,pairSq,norm_neg] at h'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

end EndWeight

theorem PairForces.initial (hf : PairForces s T x p v q h l L) (hg : Allowed g)
    (hx : Derivatives s T x v h) (hp : Derivatives s T p q l) (ht : s < T)
    (h₁ : x s = 0) (h₂ : p s = 0) :
    ∀ t ∈ Icc s T, x t = 0 ∧ p t = 0 := by
  let E (r : ℝ) := pairSq (x r) (p r)
  let J (r : ℝ) := (T-r)^2 * E r
  have he : ContinuousOn E (Icc s T) :=
    pairSq_cont (hx.primitive.continuous ht.le) (hp.primitive.continuous ht.le)
  have hj : ContinuousOn J (Icc s T) :=
    ((continuousOn_const.sub continuousOn_id).pow 2).mul he
  have hi := dt_cont_int he
  have hi' := dt_cont_int hj
  have hj₀ : 0 ≤ᵐ[dt s T] J := Eventually.of_forall fun _ =>
    mul_nonneg (sq_nonneg _) (pairSq_nonneg _ _)
  have hz : (∫ r, J r ∂dt s T) ≤ 0 := by
    by_contra! hJ
    let A := ∫ r, E r ∂dt s T
    let B := ∫ r, J r ∂dt s T
    obtain ⟨τ,hτ⟩ := exists_gt (max 0 ((A/B+|L|+1)/2))
    obtain ⟨hτ',hr⟩ := max_lt_iff.mp hτ
    have ha : 0 ≤ A := integral_nonneg (fun _ => pairSq_nonneg _ _)
    have hb : 0 < B := hJ
    have hL : L < 2*τ := by linarith only [hr,le_abs_self L,div_nonneg ha hb.le]
    have hc : Continuous (fun r => EndWeight.factor τ T r - EndWeight.val τ T r ^ 2 * L) := by
      unfold EndWeight.factor EndWeight.val;fun_prop
    have hU := EndWeight.pair hf hg hx hp ht.le h₁ h₂ τ
    have hW := integral_mono (((hi'.const_mul (2*τ-L)).sub hi).const_mul
      (Real.exp (2*τ/(2*τ-L)))) (dt_cont_int (hc.continuousOn.mul he))
      (fun r => by
        simp only [Pi.sub_apply,J]
        rw [← mul_assoc,← sub_one_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (EndWeight.remove hτ' hL r) (pairSq_nonneg _ _))
    rw [integral_const_mul,integral_sub' (hi'.const_mul _) hi,integral_const_mul] at hW
    have hw : (2*τ-L)*B - A ≤ 0 := nonpos_of_mul_nonpos_right
      (hW.trans hU) (Real.exp_pos _)
    have hh := (le_div_iff₀ hb).mpr (sub_nonpos.mp hw)
    linarith only [hh,hr,le_abs_self L]
  have h₃ := (integral_eq_zero_iff_of_nonneg_ae hj₀ hi').mp
    (hz.antisymm (integral_nonneg_of_ae hj₀))
  have h₄ : E =ᵐ[dt s T] 0 := by
    filter_upwards [h₃,dt_ae s T] with r he' hr
    exact (mul_eq_zero.mp he').resolve_left (sq_pos_of_pos (sub_pos.mpr hr.2)).ne'
  intro r hr
  have h₅ : ‖x r‖^2 + ‖p r‖^2 = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume ht.ne h₄ he continuousOn_const hr
  constructor <;> apply norm_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith only [h₅,sq_nonneg ‖x r‖,sq_nonneg ‖p r‖]

end HeatSelection
