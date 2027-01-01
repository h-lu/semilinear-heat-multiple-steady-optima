module

public import HeatProof.CubicTarget

/-!
# Change of variables from the real interval to the two collar supports
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}

theorem Probe.integral_support (h : Probe ψ) (u : ℝ → ℝ)
    (ha : a ≤ 1) (hb : 2 ≤ b) :
    (∫ t in a..b, ψ t*u t) = ∫ t, ψ t*u t ∂dt 1 2 := by
  rw [← dt_integral (ha.trans (one_le_two.trans hb)),dt,dt,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      rw [h.vanish (fun hm => ht (Icc_subset_Icc ha hb (Ioo_subset_Icc_self hm))),zero_mul])]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    rw [h.vanish (fun hm => ht (Ioo_subset_Icc_self hm)),zero_mul]).symm

theorem Probe.dilate (h : Probe ψ) (hη : 0 < η) (hd : 2*η ≤ d) (u : ℝ → ℝ) :
    (∫ t in (0:ℝ)..d, ψ (t/η)*u t) = η * sample ψ η u := by
  have he := intervalIntegral.integral_comp_div (a := 0) (b := d)
    (fun t => ψ t*u (η*t)) hη.ne'
  simp only [zero_div,mul_div_cancel₀ _ hη.ne',smul_eq_mul] at he
  rw [h.integral_support (fun t => u (η*t)) zero_le_one ((le_div_iff₀ hη).mpr hd)] at he
  exact he

theorem Probe.plus_integral (h : Probe ψ) (hη : 0 < η) (hd : η ≤ R) (u : ℝ → ℝ) :
    (∫ x, ψ ((R-x)/η)*u x ∂dt (-R) R) = η * sample ψ η (plus R u) := by
  have hi := intervalIntegral.integral_comp_sub_left (a := -R) (b := R)
    (fun t => ψ (t/η)*u (R-t)) R
  simp only [sub_sub_cancel,sub_self] at hi
  rw [dt_integral (neg_le_self (hη.le.trans hd)),hi]
  exact h.dilate hη (by linarith only [hd]) (plus R u)

theorem Probe.minus_integral (h : Probe ψ) (hη : 0 < η) (hd : η ≤ R) (u : ℝ → ℝ) :
    (∫ x, ψ ((R+x)/η)*u x ∂dt (-R) R) = η * sample ψ η (minus R u) := by
  have hi := intervalIntegral.integral_comp_add_left (a := -R) (b := R)
    (fun t => ψ (t/η)*u (t-R)) R
  simp only [add_sub_cancel_left,add_neg_cancel] at hi
  rw [dt_integral (neg_le_self (hη.le.trans hd)),hi]
  exact h.dilate hη (by linarith only [hd]) (minus R u)

theorem Probe.both_integral (h : Probe ψ) (hη : 0 < η) (hd : η ≤ R) (n : ℕ)
    (hu : ContinuousOn u (Icc (-R) R)) :
    (∫ x, mirror ψ n R η x*u x ∂dt (-R) R) = both ψ n R η u := by
  have h₁ : Continuous (fun x => ψ ((R-x)/η)) := h.smooth.continuous.comp (by fun_prop)
  have h₂ : Continuous (fun x => ψ ((R+x)/η)) := h.smooth.continuous.comp (by fun_prop)
  simp only [mirror,div_mul_eq_mul_div,integral_div,add_mul]
  have h₃ : Integrable (fun x => ψ ((R-x)/η)*u x) (dt (-R) R) :=
    (h₁.continuousOn.mul hu).integrableOn_Icc
  have h₄ : Integrable (fun x => ψ ((R+x)/η)*u x) (dt (-R) R) :=
    (h₂.continuousOn.mul hu).integrableOn_Icc
  rw [integral_add h₃ h₄,h.plus_integral hη hd,h.minus_integral hη hd]
  unfold both probeAt
  rw [pow_succ]
  field_simp

end HeatSelection.Cubic
