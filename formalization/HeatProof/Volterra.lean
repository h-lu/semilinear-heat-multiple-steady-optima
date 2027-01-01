module

public import HeatProof.Chain

/-!
# Integral equation for a globally Lipschitz vector field with L² forcing

Exponential rescaling makes the Volterra operator contractive on the
space of continuous paths for the given horizon.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t T k : ℝ} {y v W : ℝ → E}

omit [NormedSpace ℝ E] in
theorem dt_memLp (h : ContinuousOn y (Icc s T)) (p : ℝ≥0∞) : MemLp y p (dt s T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  apply MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [dt_ae_closed s T] with t ht using hC t ht

theorem Primitive.integral (h : Integrable v (dt s T)) (a : E) :
    Primitive s T (fun t => a + ∫ r, v r ∂dt s t) v :=
  ⟨h,fun t _ => by simp [dt_same]⟩

theorem dt_integral_exp (ht : 0 ≤ t) (k : ℝ) :
    (∫ r, Real.exp (k*r) * k ∂dt 0 t) = Real.exp (k*t) - 1 := by
  have hc : Continuous (fun r => Real.exp (k*r) * k) := by fun_prop
  rw [dt_integral ht,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => Real.exp (k*r)) _ (hc.intervalIntegrable _ _),mul_zero,Real.exp_zero]
  intro r _
  simpa only [mul_one] using ((hasDerivAt_id' r).const_mul k).exp

namespace Volterra

def liftPath (hT : 0 ≤ T) (k : ℝ) (v : C(Icc 0 T,E)) : ℝ → E :=
  fun r => Real.exp (k*r) • v (projIcc 0 T hT r)

theorem lift_cont (hT : 0 ≤ T) (k : ℝ) (v : C(Icc 0 T,E)) :
    Continuous (liftPath hT k v) :=
  (continuous_const.mul continuous_id).rexp.smul (v.continuous.comp continuous_projIcc)

theorem lift_diff (hT : 0 ≤ T) (k : ℝ) (v w : C(Icc 0 T,E)) (r : ℝ) :
    ‖liftPath hT k v r - liftPath hT k w r‖ ≤ Real.exp (k*r) * ‖v-w‖ := by
  unfold liftPath
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm _) (Real.exp_pos _).le

variable {A : E → E} {K : NNReal}

def rhs (hT : 0 ≤ T) (k : ℝ) (A : E → E) (W : ℝ → E) (v : C(Icc 0 T,E)) : ℝ → E :=
  W - A ∘ liftPath hT k v

theorem rhs_mem (hT : 0 ≤ T) (k : ℝ) (hA : LipschitzWith K A)
    (hW : MemLp W 2 (dt 0 T)) (v : C(Icc 0 T,E)) : MemLp (rhs hT k A W v) 2 (dt 0 T) :=
  hW.sub (dt_memLp (hA.continuous.comp (lift_cont hT k v)).continuousOn _)

def update (hT : 0 ≤ T) (k : ℝ) (x : E) (hA : LipschitzWith K A)
    (hW : MemLp W 2 (dt 0 T)) (v : C(Icc 0 T,E)) : C(Icc 0 T,E) where
  toFun r := Real.exp (-(k*r)) • (x + ∫ z, rhs hT k A W v z ∂dt 0 r)
  continuous_toFun := by
    have hc := ((Primitive.integral ((rhs_mem hT k hA hW v).integrable (by norm_num)) x).continuous hT)
    exact Continuous.smul (by fun_prop) hc.domRestrict

theorem integral_bound (ht : 0 ≤ t) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ r, ‖v r‖ ≤ C * (Real.exp (k*r) * k)) :
    ‖∫ r, v r ∂dt 0 t‖ ≤ Real.exp (k*t) * C := by
  have hc : Continuous (fun r => C * (Real.exp (k*r) * k)) := by fun_prop
  apply le_trans (norm_integral_le_of_norm_le (μ := dt 0 t) hc.integrableOn_Icc (Eventually.of_forall hb))
  rw [integral_const_mul,dt_integral_exp ht]
  linarith only [hC]

theorem update_lipschitz (hT : 0 ≤ T) (hk : 0 < k) (x : E)
    (hA : LipschitzWith K A) (hW : MemLp W 2 (dt 0 T)) :
    LipschitzWith ⟨(K:ℝ) / k,div_nonneg K.coe_nonneg hk.le⟩ (update hT k x hA hW) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm,dist_eq_norm]
  let C := (K:ℝ)/k * ‖v-w‖
  have hC : 0 ≤ C := mul_nonneg (div_nonneg K.coe_nonneg hk.le) (norm_nonneg _)
  apply (ContinuousMap.norm_le _ hC).mpr
  intro t
  have hi (z) : Integrable (rhs hT k A W z) (dt 0 t) :=
    ((rhs_mem hT k hA hW z).integrable (by norm_num)).mono_measure (dt_mono le_rfl t.property.2)
  simp only [ContinuousMap.sub_apply,update,ContinuousMap.coe_mk]
  rw [← smul_sub,add_sub_add_left_eq_sub,← integral_sub (hi v) (hi w),
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  apply integral_bound t.property.1 hC
  intro r
  simp only [rhs,Pi.sub_apply,Function.comp_apply,sub_sub_sub_cancel_left]
  apply (hA.norm_sub_le _ _).trans
  rw [norm_sub_rev]
  apply (mul_le_mul_of_nonneg_left (lift_diff hT k v w r) K.coe_nonneg).trans
  unfold C
  exact le_of_eq (by field_simp)


theorem solve [CompleteSpace E] (hT : 0 ≤ T) (x : E)
    (hA : LipschitzWith K A) (hW : MemLp W 2 (dt 0 T)) :
    ∃ y, Continuous y ∧ y 0 = x ∧ MemLp (W - A ∘ y) 2 (dt 0 T) ∧
      Primitive 0 T y (W - A ∘ y) := by
  let k := (K:ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  let L : NNReal := ⟨(K:ℝ)/k,div_nonneg K.coe_nonneg hk.le⟩
  have hcon : ContractingWith L (update hT k x hA hW) := by
    refine ⟨?_,update_lipschitz hT hk x hA hW⟩
    change (K:ℝ) / k < 1
    rw [div_lt_one hk]
    exact lt_add_one _
  let v := hcon.fixedPoint _
  have he : update hT k x hA hW v = v := hcon.fixedPoint_isFixedPt
  have hy (r : ℝ) (hr : r ∈ Icc 0 T) :
      liftPath hT k v r = x + ∫ z, rhs hT k A W v z ∂dt 0 r := by
    have hz := congrArg (fun f : C(Icc 0 T,E) => f ⟨r,hr⟩) he
    change Real.exp (-(k*r)) • (x + ∫ z, rhs hT k A W v z ∂dt 0 r) = v ⟨r,hr⟩ at hz
    unfold liftPath
    rw [show projIcc 0 T hT r = ⟨r,hr⟩ from projIcc_of_mem hT hr,← hz,
      Real.exp_neg,smul_inv_smul₀ (Real.exp_pos _).ne']
  have hy0 := hy 0 (left_mem_Icc.mpr hT)
  rw [dt_same,integral_zero_measure,add_zero] at hy0
  have hm := rhs_mem hT k hA hW v
  exact ⟨_,lift_cont hT k v,hy0,hm,hm.integrable (by norm_num),fun r hr => by
    rw [hy0];exact hy r hr⟩

end Volterra
end HeatSelection
