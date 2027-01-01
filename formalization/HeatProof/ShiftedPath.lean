module

public import HeatProof.ShiftedCost

/-!
# Cancellation on arbitrary periods including the initial trace
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {x : H g} {u : Input g} {y : Path g} {T : ℝ}
variable (hN : Test (annulus g) N)

theorem integrable_psi (hu : MemLp u 2 (dt 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (β Λ : ℝ) : Integrable (fun t => psi hN β Λ (y t) (u t)) (dt 0 T) := by
  have ho : ContinuousOn (fun t => ‖observe g (y t)‖^2) (Icc 0 T) :=
    ((observe g).continuous.comp_continuousOn hy).norm.pow 2
  have hb : ContinuousOn (fun t => ⟪bump hN,Shape (y t)⟫_ℝ) (Icc 0 T) :=
    continuousOn_const.inner (shape_cont.comp_continuousOn hy)
  exact (((norm_sq_integrable hu).div_const 2).add
    (ho.integrableOn_Icc.const_mul (β/2))).sub (hb.integrableOn_Icc.const_mul Λ)

theorem path_price (hp : Model (family g N ε β Λ)) (he : 0 < ε)
    (hy : Heat (family g N ε β Λ) T x u y) :
    cost (family g N ε β Λ) T u y - running (family g N ε β Λ) 0 0 * T =
      (∫ t, psi hN β Λ (y t) (u t) ∂dt 0 T) - ⟪basePrice hN ε Λ,y T-x⟫_ℝ := by
  let P := family g N ε β Λ
  let q := fun t => ⟪basePrice hN ε Λ,y t⟫_ℝ
  let b := fun t => psi hN β Λ (y t) (u t) - (running P (y t) (u t) - running P 0 0)
  have hq : ContinuousOn q (Icc 0 T) := continuousOn_const.inner hy.2.2.1
  have hi := integrable_psi hN hy.2.1 hy.2.2.1 β Λ
  have hj : Integrable (fun t => running P (y t) (u t) - running P 0 0) (dt 0 T) :=
    (hy.running_integrable hp).sub (integrable_const (running P 0 0))
  have hb : Integrable b (dt 0 T) := hi.sub hj
  have heq (s : ℝ) (hs : 0 < s) (hst : s < T) :
      q T - q s = ∫ r, b r ∂dt s T := by
    obtain ⟨v,hv,_,hd⟩ := (hy.balance hp.1 hs hst le_rfl).drift
    have hh : b =ᵐ[dt s T] fun t => ⟪basePrice hN ε Λ,v t⟫_ℝ := by
      filter_upwards [hd] with t ht
      dsimp only [b,P]
      rw [shift hN hp he (u := u t) (v := v t) ht,sub_sub_cancel]
    rw [integral_congr_ae hh,integral_inner hv.1]
    dsimp only [q]
    rw [← inner_sub_right,hv.2 T ⟨hst.le,le_rfl⟩,add_sub_cancel_left]
  have h₁ := closed_trace_bound hq hb hy.1 fun s hs hst => (heq s hs hst).le
  have h₂ := closed_trace_bound hq.neg hb.neg hy.1 fun s hs hst => by
    simp only [Pi.neg_apply,integral_neg,← heq s hs hst]
    simp [sub_eq_add_neg,add_comm]
  have h : q T - q 0 = ∫ t, b t ∂dt 0 T := by
    simp only [Pi.neg_apply,integral_neg] at h₂
    linarith
  dsimp only [q,b] at h
  rw [← inner_sub_right,hy.2.2.2.1,integral_sub hi hj,integral_sub (hy.running_integrable hp)
    (integrable_const (running P 0 0)),integral_const,dt_univ hy.1,sub_zero,smul_eq_mul] at h
  rw [h,sub_sub_cancel,mul_comm _ T]
  rfl

theorem loop_price (hp : Model (family g N ε β Λ)) (he : 0 < ε)
    (hy : Loop (family g N ε β Λ) T u y) :
    cost (family g N ε β Λ) T u y - running (family g N ε β Λ) 0 0 * T =
      ∫ t, psi hN β Λ (y t) (u t) ∂dt 0 T := by
  rw [path_price hN hp he hy.2.1,hy.2.2,sub_self,inner_zero_right,sub_zero]

end HeatSelection.Switch
