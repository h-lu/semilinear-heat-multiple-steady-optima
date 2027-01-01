module

public import HeatProof.GateMotion

/-!
# Heat comparison with a boundary value at infinite time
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
variable {j : Path g} {b : H g} (hu : Response T x f u)
include hu

theorem add (hv : Response T y j v) : Response T (x+y) (f+j) (u+v) := by
  simpa only [sub_neg_eq_add] using hu.sub hv.neg

theorem monotone (hg : Allowed g) (hv : Response T y j v)
    (hxy : x ≤ y) (hfj : ∀ r ∈ Icc 0 T, f r ≤ j r) : u T ≤ v T := by
  apply sub_nonneg.mp
  apply (Lp.coeFn_nonneg _).mp
  exact (hv.sub hu).positive hg ((Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr hxy))
    (fun r hr => (Lp.coeFn_nonneg _).mpr (sub_nonneg.mpr (hfj r hr)))

theorem hom_lower (hg : Allowed g) (hv : Response T x 0 v)
    (hf : ∀ r ∈ Icc 0 T, 0 ≤ f r) : v T ≤ u T :=
  hv.monotone hg hu le_rfl hf

end Response

theorem remote_nonneg (hg : Allowed g) (C : ℝ)
    (h : ∀ T : ℝ, 0 ≤ T → ∃ (a : H g) (j v : Path g), Response T a j v ∧
      v T = z ∧ ‖a‖ ≤ C ∧ ∀ r ∈ Icc 0 T, 0 ≤ j r) : 0 ≤ z := by
  obtain ⟨p⟩ := exists_mode hg
  choose a j v hv he ha hj using fun n : ℕ => h n (Nat.cast_nonneg n)
  choose w hw using fun n : ℕ => homogeneous hg (Nat.cast_nonneg n) (a n)
  have ht : Tendsto (fun n : ℕ => w n n) atTop (𝓝 0) := by
    have hp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop p.pos)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl := hp.mul_const C
    simp only [zero_mul,Function.comp_apply,← neg_mul] at hl
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (p.dissipate hg (hw n)).trans (mul_le_mul_of_nonneg_left (ha n) (Real.exp_pos _).le)) hl
  exact le_of_tendsto' ht (fun n => ((hv n).hom_lower hg (hw n) (hj n)).trans_eq (he n))

theorem driven (ht : 0 ≤ T) (hx : Dirichlet x (x+k • x-y)) :
    Response T x (fun t => Real.exp (k*t) • y) (fun t => Real.exp (k*t) • x) := by
  let v (t : ℝ) := (Real.exp (k*t)*k) • x
  let l (t : ℝ) := Real.exp (k*t) • (x+k • x-y)
  have hc (u : H g) : Continuous (fun t => Real.exp (k*t) • u) := by fun_prop
  have hd : Continuous v := by unfold v;fun_prop
  have he (t : ℝ) : HasDerivAt (fun t => Real.exp (k*t) • x) (v t) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul k).exp.smul_const x)
  refine ⟨ht,dt_memLp ((hc y).sub (hc x)).continuousOn 2,(hc x).continuousOn,by simp,?_⟩
  intro s _ hs
  refine ⟨v,l,⟨dt_memLp hd.continuousOn 2,dt_memLp (hc _).continuousOn 2,?_,
    Eventually.of_forall fun t => hx.smul _⟩,?_⟩
  · intro t ht
    rw [dt_integral ht.1,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => he t) (hd.intervalIntegrable _ _)]
    exact (add_sub_cancel _ _).symm
  filter_upwards with t
  simp only [v,l,Pi.sub_apply,mul_smul,smul_sub,smul_add]
  abel

theorem resting (ht : 0 ≤ T) (hx : Dirichlet x (x-y)) (c : ℝ) :
    Response T (c • x) (fun _ => c • y) (fun _ => c • x) := by
  have hd : Dirichlet (c • x) (c • x+(0:ℝ) • c • x-c • y) := by
    simpa only [zero_smul,add_zero,smul_sub] using hx.smul c
  simpa using driven ht hd

end PrincipalHeat
end HeatSelection.Switch
