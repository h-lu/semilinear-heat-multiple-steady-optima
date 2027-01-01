module

public import HeatProof.ScreenedHeat

/-!
Propagation with the exact first eigenvalue of the screened Dirichlet operator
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


theorem exponential_response (ht : 0 ≤ T) (hx : Dirichlet x (x-k • x)) :
    Response T x 0 (fun t => Real.exp (-k*t) • x) := by
  let y (t : ℝ) := Real.exp (-k*t) • x
  let v (t : ℝ) := (Real.exp (-k*t)*(-k)) • x
  let l (t : ℝ) := Real.exp (-k*t) • (x-k • x)
  have hc : Continuous y := by unfold y;fun_prop
  have hd : Continuous v := by unfold v;fun_prop
  have hl : Continuous l := by unfold l;fun_prop
  have he (t : ℝ) : HasDerivAt y (v t) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (-k)).exp.smul_const x)
  refine ⟨ht,MemLp.zero.sub (dt_memLp hc.continuousOn 2),hc.continuousOn,by simp,?_⟩
  intro s _ hs
  refine ⟨v,l,⟨dt_memLp hd.continuousOn 2,dt_memLp hl.continuousOn 2,?_,
    Eventually.of_forall fun t => hx.smul _⟩,?_⟩
  · intro t ht
    rw [dt_integral ht.1,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => he t) (hd.intervalIntegrable _ _)]
    exact (add_sub_cancel _ _).symm
  filter_upwards with t
  simp only [v,l,Pi.sub_apply,Pi.zero_apply,zero_sub,mul_smul,neg_smul,smul_neg,smul_sub]
  abel

namespace Mode
variable (p : Mode g)

theorem graph : Dirichlet p.φ (p.φ-p.rate • p.φ) := p.ground.graph

theorem strict (hg : Allowed g) : ∀ᵐ ξ ∂dx g, 0 < p.φ ξ :=
  p.ground.floor.strict hg p.ground.pos

theorem response (ht : 0 ≤ T) (b : ℝ) :
    Response T (b • p.φ) 0 (fun t => Real.exp (-p.rate*t) • b • p.φ) := by
  apply exponential_response ht
  simpa only [smul_sub,smul_comm b p.rate] using p.graph.smul b

theorem pair (hu : Response T x 0 u) :
    ⟪u T,p.φ⟫_ℝ = Real.exp (-p.rate*T)*⟪x,p.φ⟫_ℝ := by
  have hh := hu.heat.pairing (exponential_response hu.time p.graph).heat
  simp only [Pi.sub_apply,Pi.zero_apply,zero_sub,inner_neg_left,inner_neg_right,
    sub_self,integral_zero,sub_eq_zero,real_inner_smul_right] at hh
  exact hh

theorem gap (hg : Allowed g) : ∃ k : ℝ, 0 < k ∧ ∀ x y : H g,
    Dirichlet x y → ⟪x,p.φ⟫_ℝ = 0 → (p.rate+k)*‖x‖^2 ≤ ⟪x,x-y⟫_ℝ := by
  obtain ⟨k,hk,hh⟩ := p.ground.transverse hg
  refine ⟨k,hk,fun x y hd he => ?_⟩
  have hl := hh x y hd
  rw [he,smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hl
  linarith only [hl]

end Mode

end PrincipalHeat
end HeatSelection.Switch
