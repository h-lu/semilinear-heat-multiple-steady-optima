module

public import HeatProof.OptimalMotion

/-!
Finite time comparison estimates for the two shifted equations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace PrincipalHeat
variable {hg : Allowed g} {x y z : H g} {r t s T k : ℝ} {u v f : Path g}


namespace Response
variable (hu : Response T x f u)
include hu

theorem bound (hg : Allowed g) (hk : 0 ≤ k) (hx : BoundedBy x k)
    (hf : ∀ t ∈ Icc 0 T, BoundedBy (f t) k) : BoundedBy (u T) k := by
  have ha := hu.upper hg hk (Eventually.mono hx fun _ hh => (le_abs_self _).trans hh)
    ((dt_ae_closed 0 T).mono fun t ht => Eventually.mono (hf t ht) fun _ hh => (le_abs_self _).trans hh)
  have hb : ∀ᵐ ξ ∂dx g, (-u) T ξ ≤ k := by
    apply hu.neg.upper hg hk
    · filter_upwards [hx,Lp.coeFn_neg x] with ξ h he
      rw [he,Pi.neg_apply]
      exact (neg_le_abs _).trans h
    filter_upwards [dt_ae_closed 0 T] with t ht
    filter_upwards [hf t ht,Lp.coeFn_neg (f t)] with ξ h he
    rw [Pi.neg_apply,he,Pi.neg_apply]
    exact (neg_le_abs _).trans h
  filter_upwards [ha,hb,Lp.coeFn_neg (u T)] with ξ h₁ h₂ he
  rw [Pi.neg_apply,he,Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

theorem positive (hg : Allowed g) (hx : Positive x)
    (hf : ∀ t ∈ Icc 0 T, Positive (f t)) : Positive (u T) := by
  have hh : ∀ᵐ ξ ∂dx g, (-u) T ξ ≤ 0 := by
    apply hu.neg.upper hg le_rfl
    · filter_upwards [hx,Lp.coeFn_neg x] with ξ h he
      rwa [he,Pi.neg_apply,neg_nonpos]
    filter_upwards [dt_ae_closed 0 T] with t ht
    filter_upwards [hf t ht,Lp.coeFn_neg (f t)] with ξ h he
    rwa [Pi.neg_apply,he,Pi.neg_apply,neg_nonpos]
  filter_upwards [hh,Lp.coeFn_neg (u T)] with ξ h he
  rwa [Pi.neg_apply,he,Pi.neg_apply,neg_nonpos] at h

theorem forced (hg : Allowed g) (hk : 0 ≤ k)
    (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ k) : ‖u T‖ ≤ ‖x‖+k := by
  have hb := weighted_trace_bound (k := 1) hu.cont hu.time (integrable_const (k^2)) (by
    intro s hs ht
    obtain ⟨v,l,hv,he⟩ := hu.trace s hs ht
    refine ⟨v,hv.primitive,?_⟩
    filter_upwards [he,hv.2.2.2,dt_ae_closed s T] with t h₁ hd hh
    rw [h₁,inner_add_right,inner_sub_right,real_inner_self_eq_norm_sq]
    have h₂ := (real_inner_le_norm (u t) (f t)).trans (mul_le_mul_of_nonneg_left
      (hf t ⟨hs.le.trans hh.1,hh.2⟩) (norm_nonneg _))
    linarith only [hd.energy hg,mul_nonneg (gap_pos hg).le (sq_nonneg ‖u t‖),
      h₂,sq_nonneg (‖u t‖-k)])
  have hi := growth_integral (B := k^2) one_pos hu.time
  simp only [one_mul,one_pow,div_one] at hi
  simp only [one_mul,hi,hu.start] at hb
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (Real.exp_pos T)
  have he := Real.one_le_exp_iff.mpr hu.time
  linarith only [hb,le_mul_of_one_le_left (sq_nonneg ‖x‖) he,sq_nonneg k,
    show 0 ≤ Real.exp T * ‖x‖ * k by positivity]

end Response

end PrincipalHeat
end HeatSelection.Switch
