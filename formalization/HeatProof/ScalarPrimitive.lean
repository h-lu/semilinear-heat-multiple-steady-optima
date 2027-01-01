module

public import HeatProof.IntervalDomain

/-!
# Scalar calculus on closed subintervals
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem Primitive.of_deriv (_ha : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (h : ∀ x ∈ Ioo a b, HasDerivAt u (v x) x) :
    Primitive a b u v := by
  have hi := hv.integrableOn_Icc (μ := volume)
  refine ⟨hi,fun r hr => ?_⟩
  rw [dt_integral hr.1,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hr.1 (hu.mono (Icc_subset_Icc_right hr.2)) (fun x hx => h x ⟨hx.1,hx.2.trans_le hr.2⟩)
      ((dt_integrable_iff hr.1).mp ((show Integrable v (dt a b) from hi).mono_measure
        (dt_mono le_rfl hr.2)))]
  abel

theorem Primitive.of_deriv_all (hv : Continuous v) (h : ∀ x, HasDerivAt u (v x) x) (ha : a ≤ b) :
    Primitive a b u v :=
  of_deriv ha (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).continuousOn
    hv.continuousOn (fun x _ => h x)

theorem Primitive.prod (hu : Primitive a b u v) (hw : Primitive a b w h) (ha : a ≤ b) :
    Primitive a b (fun x => u x*w x) (fun x => v x*w x+u x*h x) := by
  have he {t : ℝ} (ht : t ≤ b) (ha' : a ≤ t) :
      (fun x => v x*w x+u x*h x) =ᵐ[dt a t] deriv (u*w) := by
    filter_upwards [ae_mono (dt_mono le_rfl ht) (hu.hasDeriv ha),
      ae_mono (dt_mono le_rfl ht) (hw.hasDeriv ha)] with x hx hx'
    exact (hx.mul hx').deriv.symm
  refine ⟨((dt_integrable_iff ha).mpr (((hu.ac ha).mul (hw.ac ha)).intervalIntegrable_deriv)).congr
    (he le_rfl ha).symm,?_⟩
  intro t ht
  have hh := ((hu.restrict le_rfl ht.2).ac ht.1).mul ((hw.restrict le_rfl ht.2).ac ht.1)
  rw [integral_congr_ae (he ht.2 ht.1),dt_integral ht.1,hh.integral_deriv_eq_sub]
  simp only [Pi.mul_apply]
  ring

theorem Primitive.change (hu : Primitive a b u v) (ha : a ≤ b) :
    (∫ x, v x ∂dt a b) = u b-u a :=
  eq_sub_of_add_eq' (hu.2 b (right_mem_Icc.mpr ha)).symm

theorem Primitive.prod_change (hu : Primitive a b u v) (hw : Primitive a b w h) (ha : a ≤ b) :
    (∫ x, v x*w x ∂dt a b) + (∫ x, u x*h x ∂dt a b) = u b*w b-u a*w a := by
  have hi : Integrable (fun x => v x*w x) (dt a b) :=
    (dt_integrable_iff ha).mpr (((dt_integrable_iff ha).mp hu.1).mul_continuousOn
      (by rw [uIcc_of_le ha]; exact hw.continuous ha))
  have hj : Integrable (fun x => u x*h x) (dt a b) :=
    (dt_integrable_iff ha).mpr (((dt_integrable_iff ha).mp hw.1).continuousOn_mul
      (by rw [uIcc_of_le ha]; exact hu.continuous ha))
  rw [← integral_add hi hj]
  exact (hu.prod hw ha).change ha

theorem Primitive.const_mul (hu : Primitive a b u v) (c : ℝ) :
    Primitive a b (fun x => c*u x) (fun x => c*v x) := by
  refine ⟨hu.1.const_mul c,fun x hx => ?_⟩
  rw [integral_const_mul,← mul_add,← hu.2 x hx]

theorem Primitive.neg (hu : Primitive a b u v) :
    Primitive a b (fun x => -u x) (fun x => -v x) := by
  simpa only [neg_one_mul] using hu.const_mul (-1)

theorem Primitive.add (hu : Primitive a b u v) (hw : Primitive a b w h) :
    Primitive a b (fun x => u x+w x) (fun x => v x+h x) := by
  refine ⟨hu.1.add hw.1,fun x hx => ?_⟩
  dsimp only
  rw [integral_add (hu.1.mono_measure (dt_mono le_rfl hx.2))
    (hw.1.mono_measure (dt_mono le_rfl hx.2)),hu.2 x hx,hw.2 x hx]
  ring

end HeatSelection
