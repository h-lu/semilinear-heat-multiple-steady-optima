module

public import HeatProof.Damping

/-!
# A bounded time-dependent potential with the genuine Dirichlet graph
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

namespace Coefficient
variable (Q : Coefficient K)

include Q in
theorem nonneg : 0 ≤ K := (Q.bounds 0).1.trans (Q.bounds 0).2

theorem cont_path (hy : ContinuousOn y (Icc s T)) (hp : ContinuousOn p (Icc s T)) :
    ContinuousOn (fun t => Q.act (y t) (p t)) (Icc s T) :=
  Q.continuous.comp_continuousOn (hy.prodMk hp)

theorem damped_lip (hg : Allowed g) (ht : 0 ≤ T)
    {U V : L2time 0 T (H g)} {l : Path g}
    (hy : Damped K T U y v h) (hz : Damped K T V z w l)
    {A B : L2time 0 T (H g)}
    (ha : ∀ᵐ t ∂dt 0 T, A t = W t + Q.act (p t) (y t))
    (hb : ∀ᵐ t ∂dt 0 T, B t = W t + Q.act (p t) (z t)) :
    dist A B ≤ K / (gap g+K) * dist U V := by
  have hd := hy.sub hz
  have h₀ := Q.nonneg
  have h₁ := add_pos_of_pos_of_nonneg (gap_pos hg) h₀
  have hc := hd.2.1.primitive.continuous ht
  have hm := dt_memLp hc 2
  have he := hd.gain hg h₀ ht ((Lp.memLp U).sub (Lp.memLp V))
  have hu : ‖U-V‖^2 = ∫ r, ‖((⇑U) - (⇑V)) r‖^2 ∂dt 0 T := by
    rw [norm_sq_L2]
    exact integral_congr_ae ((Lp.coeFn_sub U V).mono fun _ h => by simp only [h])
  rw [← hu,← norm_sq_toLp hm,← mul_pow] at he
  have hh := (sq_le_sq₀ (mul_nonneg h₁.le (norm_nonneg _)) (norm_nonneg _)).mp he
  have h2 : ‖A-B‖ ≤ K * ‖hm.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ha,hb,Lp.coeFn_sub A B,hm.coeFn_toLp] with r hA hB hr hs
    simp only [hr,Pi.sub_apply,hA,hB,add_sub_add_left_eq_sub,Q.act_sub,hs]
    exact Q.act_le _ _
  rw [dist_eq_norm,dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ h₁]
  exact (mul_le_mul_of_nonneg_right h2 h₁.le).trans (by
    rw [mul_assoc,mul_comm _ (gap g+K)]
    exact mul_le_mul_of_nonneg_left hh h₀)

theorem solve (hg : Allowed g) (ht : 0 ≤ T)
    (hy : ContinuousOn y (Icc 0 T)) (hw : MemLp W 2 (dt 0 T)) :
    ∃ p v h, p 0 = 0 ∧ Derivatives 0 T p v h ∧
      (∀ᵐ t ∂dt 0 T, v t - h t + Q.act (y t) (p t) = W t) ∧
      (∫ r, ‖v r‖^2 ∂dt 0 T) ≤ ∫ r, ‖W r + Q.other.act (y r) (p r)‖^2 ∂dt 0 T := by
  choose Z V H₀ he hm using fun b : L2time 0 T (H g) =>
    damped_solve hg Q.nonneg ht (Lp.memLp b)
  have hB (b : L2time 0 T (H g)) := hw.add (dt_memLp
    (Q.other.cont_path hy ((he b).2.1.primitive.continuous ht)) 2)
  let B b := (hB b).toLp _
  have hpos := add_pos_of_pos_of_nonneg (gap_pos hg) Q.nonneg
  let d : NNReal := ⟨K/(gap g+K),div_nonneg Q.nonneg hpos.le⟩
  have hc : ContractingWith d B := by
    constructor
    · change K/(gap g+K) < 1
      rw [div_lt_one hpos]
      exact lt_add_of_pos_left K (gap_pos hg)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact Q.other.damped_lip (W := W) (p := y) hg ht (he a) (he b)
      (A := B a) (B := B b) (hB a).coeFn_toLp (hB b).coeFn_toLp
  let b := hc.fixedPoint B
  have hb : B b = b := hc.fixedPoint_isFixedPt
  have hh : ∀ᵐ t ∂dt 0 T, b t = W t + Q.other.act (y t) (Z b t) := by
    exact EventuallyEq.trans (congrArg (fun c : L2time 0 T (H g) => ⇑c) hb.symm).eventuallyEq
      (hB b).coeFn_toLp
  refine ⟨Z b,V b,H₀ b,(he b).1,(he b).2.1,?_,(hm b).trans_eq ?_⟩
  · filter_upwards [(he b).2.2,hh] with t h₁ h₂
    have heq : Q.other.act (y t) (Z b t) = K • Z b t - Q.act (y t) (Z b t) := by
      apply Lp.ext
      filter_upwards [Q.other.act_ae (y t) (Z b t),Lp.coeFn_sub (K • Z b t)
        (Q.act (y t) (Z b t)),Lp.coeFn_smul K (Z b t),Q.act_ae (y t) (Z b t)]
        with ξ h₃ h₄ h₅ h₆
      rw [h₃,h₄,Pi.sub_apply,h₅,Pi.smul_apply,smul_eq_mul,h₆]
      exact sub_mul _ _ _
    rw [h₂,heq] at h₁
    exact add_right_cancel (b := K • Z b t) (by
      rw [add_right_comm,h₁];abel)
  exact integral_congr_ae (hh.mono fun r hr => by simp only [hr])

end Coefficient

end HeatSelection
