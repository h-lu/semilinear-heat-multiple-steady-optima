module

public import HeatProof.CompactClosing

/-!
# Period-independent bounds for the common traces using both exponential weights
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

open Datum
variable {D : Datum g} {B : Form g} {c z l R : ℝ}


theorem cyclic_scalar {d x y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hh : x-y ≤ Real.exp (-2*d)*x-y*Real.exp (-d)) : x ≤ y := by
  have h₁ : Real.exp (-2*d) ≤ Real.exp (-d) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp (-2*d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₂)
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hy]

theorem periodic_right (hg : Growing D B) (hb : ‖B‖ ≤ c)
    (hz : z*c ≤ 1) (hn : 0 < z)
    (h : ClosedArc D.ref t X f) (ho : FastOn D (Icc 0 t) X) (ht : 0 < t)
    (hf : ∀ r ∈ Icc 0 t, ‖f r‖ ≤ R) :
    B (X 0) (X 0) ≤ c^2*R^2/z := by
  apply cyclic_scalar (mul_pos hn ht) (by positivity)
  have he := trace_gauge_bound hg hb (z := z) (l := 0) (R := R)
    (by rwa [abs_of_pos hn]) hn.ne' h.1 ho Subset.rfl ht.le (by
      intro r hr
      apply (pow_le_pow_left₀ (norm_nonneg _) (hf r hr) 2).trans
      exact le_mul_of_one_le_right (sq_nonneg _)
        (Real.one_le_exp (mul_nonneg hn.le (sub_nonneg.mpr hr.1))))
  simpa only [traceGauge,h.2,sub_zero,mul_zero,Real.exp_zero,one_mul,mul_one,
    mul_assoc,neg_mul] using he

theorem periodic_left (hg : Growing D B) (hb : ‖B‖ ≤ c)
    (hz : z*c ≤ 1) (hn : 0 < z)
    (h : ClosedArc D.ref t X f) (ho : FastOn D (Icc 0 t) X) (ht : 0 < t)
    (hf : ∀ r ∈ Icc 0 t, ‖f r‖ ≤ R) :
    -B (X 0) (X 0) ≤ c^2*R^2/z := by
  apply cyclic_scalar (mul_pos hn ht) (by positivity)
  have he := trace_gauge_bound hg hb (z := -z) (l := t) (R := R)
    (by rwa [abs_neg,abs_of_pos hn]) (neg_ne_zero.mpr hn.ne') h.1 ho Subset.rfl ht.le (by
      intro r hr
      apply (pow_le_pow_left₀ (norm_nonneg _) (hf r hr) 2).trans
      exact le_mul_of_one_le_right (sq_nonneg _)
        (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn.le)
          (sub_nonpos.mpr hr.2))))
  simp only [traceGauge,h.2,sub_self,mul_zero,Real.exp_zero,one_mul,mul_one,div_neg_eq_neg_div,
    neg_neg,show -2*(-z)*(0-t) = -2*(z*t) by ring,show z*(0-t) = -(z*t) by ring] at he
  linarith only [he]

theorem trace_control (D : Datum g) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃t X f R⦄, 0 < t → ClosedArc D.ref t X f →
      FastOn D (Icc 0 t) X → 0 ≤ R → (∀ r ∈ Icc 0 t, ‖f r‖ ≤ R) → ‖X 0‖ ≤ K*R := by
  obtain ⟨L⟩ := D.forms
  let c := 1+‖L.left‖+‖L.right‖
  have hc : 0 < c := by unfold c; positivity
  have hl : ‖L.left‖ ≤ c := by unfold c;linarith [norm_nonneg L.right]
  have hr : ‖L.right‖ ≤ c := by unfold c;linarith [norm_nonneg L.left]
  refine ⟨Real.sqrt (2*c^2/c⁻¹),by positivity,?_⟩
  intro t X f R ht h ho hh hf
  have he := (inv_mul_cancel₀ hc.ne').le
  have h₁ := periodic_left L.state hl he (inv_pos.mpr hc) h ho ht hf
  have h₂ := periodic_right L.adjoint hr he (inv_pos.mpr hc) h ho ht hf
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,L.sum (X 0)]

end Spectral
end HeatSelection.Switch
