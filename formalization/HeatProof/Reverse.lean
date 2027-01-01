module

public import HeatProof.Dominance

/-!
# Reversing time and pairing Bochner primitives
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

def backwards {E : Type} (T : ℝ) (f : ℝ → E) (t : ℝ) := f (T-t)

@[simp] theorem backwards_start {E : Type} (T : ℝ) (f : ℝ → E) :
    backwards T f 0 = f T := by simp [backwards]

@[simp] theorem backwards_end {E : Type} (T : ℝ) (f : ℝ → E) :
    backwards T f T = f 0 := by simp [backwards]

@[simp] theorem backwards_invol {E : Type} (T : ℝ) (f : ℝ → E) :
    backwards T (backwards T f) = f := by ext; simp [backwards]

theorem backwards_dt (T a b : ℝ) :
    MeasurePreserving (fun r => T-r) (dt a b) (dt (T-b) (T-a)) := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
    (measurableSet_Icc (a := T-b) (b := T-a))
  rwa [show (fun r => T - r) ⁻¹' Icc (T-b) (T-a) = Icc a b by
    ext; simp] at h

theorem backwards_whole (T : ℝ) :
    MeasurePreserving (fun r => T-r) (dt 0 T) (dt 0 T) := by
  simpa using backwards_dt T 0 T

theorem backwards_cont {E : Type} [TopologicalSpace E] {f : ℝ → E}
    (h : ContinuousOn f (Icc 0 T)) : ContinuousOn (backwards T f) (Icc 0 T) :=
  h.comp (continuousOn_const.sub continuousOn_id)
    (fun _ hr => ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩)

theorem Primitive.reverse (hy : Primitive (T-b) (T-a) y v) :
    Primitive a b (backwards T y) (-(backwards T v)) := by
  have hm := backwards_dt T a b
  refine ⟨(hm.integrable_comp_of_integrable hy.1).neg,fun r hr => ?_⟩
  have he := hy.2 (T-r) ⟨sub_le_sub_left hr.2 _,sub_le_sub_left hr.1 _⟩
  have H := hy.2 _ (right_mem_Icc.mpr (sub_le_sub_left (hr.1.trans hr.2) T))
  have hk := dt_integral_add (sub_le_sub_left hr.2 T) (sub_le_sub_left hr.1 T) hy.1
  simp only [backwards,Pi.neg_apply,integral_neg,
    (backwards_dt T a r).integral_comp (MeasurableEquiv.subLeft T).measurableEmbedding v]
  rw [H,he,← hk]
  abel

theorem Derivatives.reverse (hy : Derivatives (T-b) (T-a) y v h) :
    Derivatives a b (backwards T y) (-(backwards T v)) (backwards T h) :=
  ⟨(hy.1.comp_measurePreserving (backwards_dt T a b)).neg,
    hy.2.1.comp_measurePreserving (backwards_dt T a b),hy.primitive.reverse.2,
    (backwards_dt T a b).quasiMeasurePreserving.ae hy.2.2.2⟩

theorem Derivatives.reverse_full (hy : Derivatives 0 T y v h) :
    Derivatives 0 T (backwards T y) (-(backwards T v)) (backwards T h) :=
  Derivatives.reverse (by simpa using hy)

theorem dt_inner_integrable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f w : ℝ → E} (hf : MemLp f 2 (dt a b)) (hw : MemLp w 2 (dt a b)) :
    Integrable (fun r => ⟪f r,w r⟫_ℝ) (dt a b) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hw.toLp _)).congr
  filter_upwards [hf.coeFn_toLp,hw.coeFn_toLp] with r hr hr' using by rw [hr,hr']

theorem Primitive.ac_inner (hy : Primitive a b y v) (hz : Primitive a b z h) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun r => ⟪y r,z r⟫_ℝ) a b := by
  have he : (fun r => ⟪y r,z r⟫_ℝ) =
      fun r => (1/2)*(‖y r‖^2 + ‖z r‖^2 - ‖y r-z r‖^2) := by
    funext r
    rw [norm_sub_sq_real]
    ring
  rw [he]
  exact (((hy.ac_sq hab).add (hz.ac_sq hab)).sub ((hy.sub hz).ac_sq hab)).const_mul _

theorem Primitive.inner_integral (hy : Primitive a b y v) (hz : Primitive a b z h) (hab : a ≤ b) :
    (∫ r, ⟪y r,h r⟫_ℝ + ⟪v r,z r⟫_ℝ ∂dt a b) = ⟪y b,z b⟫_ℝ - ⟪y a,z a⟫_ℝ := by
  have he : (fun r => ⟪y r,h r⟫_ℝ + ⟪v r,z r⟫_ℝ) =ᵐ[dt a b]
      deriv (fun r => ⟪y r,z r⟫_ℝ) := by
    filter_upwards [hy.hasDeriv hab,hz.hasDeriv hab] with r hr hr' using (hr.inner ℝ hr').deriv.symm
  rw [integral_congr_ae he,dt_integral hab]
  exact (hy.ac_inner hz hab).integral_deriv_eq_sub

end HeatSelection
