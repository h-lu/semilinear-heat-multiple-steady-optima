module

public import HeatProof.Adjoint

/-!
# Dilation of a time segment, its Lebesgue measure and its strong derivative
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
variable {d θ M L S : ℝ}

section
variable {E : Type}

def dilate (d : ℝ) (u : ℝ → E) (r : ℝ) := u (d*r)

@[simp] theorem dilate_start (d : ℝ) (u : ℝ → E) : dilate d u 0 = u 0 := by simp [dilate]

theorem dilate_dt (hd : 0 < d) (s t : ℝ) :
    Measure.map (fun r => d*r) (dt s t) = ENNReal.ofReal |d⁻¹| • dt (d*s) (d*t) := by
  have hm : Measurable (fun r => d*r) := measurable_const.mul measurable_id
  have h := Measure.restrict_map (μ := volume) hm
    (measurableSet_Icc (a := d*s) (b := d*t))
  rw [Real.map_volume_mul_left hd.ne',Measure.restrict_smul,
    show (fun r => d*r) ⁻¹' Icc (d*s) (d*t) = Icc s t by
      ext; simp [mul_le_mul_iff_right₀ hd]] at h
  exact h.symm

theorem dilate_ae (hd : 0 < d) {Q : ℝ → Prop}
    (hh : ∀ᵐ r ∂dt (d*s) (d*t), Q r) :
    ∀ᵐ r ∂dt s t, Q (d*r) := by
  have hm : Measurable (fun r => d*r) := measurable_const.mul measurable_id
  apply ae_of_ae_map hm.aemeasurable
  rw [dilate_dt hd]
  exact Measure.ae_smul_measure hh _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {U : ℝ → E}

omit [NormedSpace ℝ E] in
theorem dilate_mem (hd : 0 < d) (h : MemLp U 2 (dt (d*s) (d*t))) :
    MemLp (dilate d U) 2 (dt s t) := by
  have hm : Measurable (fun r => d*r) := measurable_const.mul measurable_id
  exact MemLp.comp_of_map (f := fun r => d*r)
    (by rw [dilate_dt hd];exact h.smul_measure ENNReal.ofReal_ne_top) hm.aemeasurable

theorem dilate_integral (hd : 0 < d) (hs : s ≤ t) (U : ℝ → E) :
    d • (∫ r, U (d*r) ∂dt s t) = ∫ r, U r ∂dt (d*s) (d*t) := by
  rw [dt_integral hs,dt_integral (mul_le_mul_of_nonneg_left hs hd.le)]
  exact intervalIntegral.smul_integral_comp_mul_left _ _

theorem dilate_range (hd : 0 < d) {r : ℝ} (hr : r ∈ Icc s t) :
    d*r ∈ Icc (d*s) (d*t) :=
  ⟨mul_le_mul_of_nonneg_left hr.1 hd.le,mul_le_mul_of_nonneg_left hr.2 hd.le⟩

omit [NormedSpace ℝ E] in
theorem dilate_cont (hd : 0 < d) (h : ContinuousOn U (Icc (d*s) (d*t))) :
    ContinuousOn (dilate d U) (Icc s t) :=
  h.comp (continuousOn_const.mul continuousOn_id) (fun _ hr => dilate_range hd hr)

end

theorem Derivatives.dilate (hd : 0 < d) (hy : Derivatives (d*s) (d*t) y v h) :
    Derivatives s t (dilate d y) (d • dilate d v) (dilate d h) := by
  refine ⟨(dilate_mem hd hy.1).const_smul d,dilate_mem hd hy.2.1,?_,
    dilate_ae hd hy.2.2.2⟩
  intro r hr
  simp only [HeatSelection.dilate,Pi.smul_apply,integral_smul,dilate_integral hd hr.1]
  exact hy.2.2.1 _ (dilate_range hd hr)

end HeatSelection
