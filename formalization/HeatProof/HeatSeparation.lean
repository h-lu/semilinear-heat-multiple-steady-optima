module

public import HeatProof.HeatEigenPath

/-!
Separation of the slowest homogeneous heat signal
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


theorem Response.decay (hu : Response T x 0 u)
    (h : ∀ s, 0 < s → s < T → ∃ v, Primitive s T u v ∧
      ∀ᵐ r ∂dt s T, k * ‖u r‖^2 + ⟪u r,v r⟫_ℝ ≤ 0) :
    ‖u T‖ ≤ Real.exp (-k*T)*‖x‖ := by
  have hb := weighted_trace_bound (k := 2*k) hu.cont hu.time (integrable_const (0:ℝ)) (by
    intro s hs ht
    obtain ⟨v,hv,he⟩ := h s hs ht
    exact ⟨v,hv,he.mono (fun r hr => by linarith only [hr])⟩)
  rw [hu.start] at hb
  simp only [mul_zero,integral_zero,sub_nonpos] at hb
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rwa [mul_pow,← Real.exp_nat_mul, mul_comm (‖u T‖^2),← mul_assoc,Nat.cast_ofNat]

theorem Response.norm (hu : Response T x 0 u) (hg : Allowed g) :
    ‖u T‖ ≤ Real.exp (-T)*‖x‖ := by
  rw [show -T = -(1:ℝ)*T by ring]
  apply hu.decay
  intro s hs ht
  obtain ⟨v,l,hv,he⟩ := hu.trace s hs ht
  refine ⟨v,hv.primitive,?_⟩
  filter_upwards [he,hv.2.2.2] with t ht hd
  rw [ht,Pi.zero_apply,zero_sub,inner_add_right,inner_neg_right,real_inner_self_eq_norm_sq]
  linarith only [hd.energy hg,mul_nonneg (gap_pos hg).le (sq_nonneg ‖u t‖)]

namespace Mode
variable (p : Mode g)

theorem separate (hg : Allowed g) : ∃ k : ℝ, 0 < k ∧ ∀ {T : ℝ} {x : H g} {u : Path g},
    Response T x 0 u → ‖u T - Real.exp (-p.rate*T) • ⟪x,p.φ⟫_ℝ • p.φ‖ ≤
      Real.exp (-(p.rate+k)*T)*‖x-⟪x,p.φ⟫_ℝ • p.φ‖ := by
  obtain ⟨k,hk,hh⟩ := p.gap hg
  refine ⟨k,hk,?_⟩
  intro T x u hu
  have hw := hu.sub (p.response hu.time ⟪x,p.φ⟫_ℝ)
  rw [sub_self] at hw
  apply hw.decay
  intro s hs ht
  obtain ⟨v,l,hv,he⟩ := hw.trace s hs ht
  refine ⟨v,hv.primitive,?_⟩
  filter_upwards [he,hv.2.2.2,dt_ae_closed s T] with t h₁ hd hm
  have hp := p.pair (hw.restrict (hs.le.trans hm.1) hm.2)
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,p.unit,one_pow,
    mul_one,sub_self,mul_zero] at hp
  have he' := hh _ _ hd hp
  rw [h₁,Pi.zero_apply,zero_sub,← sub_eq_add_neg,← neg_sub _ (l t),inner_neg_right]
  rwa [← sub_eq_add_neg,sub_nonpos]

end Mode

end PrincipalHeat
end HeatSelection.Switch
