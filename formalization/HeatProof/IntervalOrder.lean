module

public import HeatProof.IntervalGraph

/-!
# Integral comparison for the scalar equations on each exterior interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem increasing (hu : Primitive a b u v) (hv : ∀ᵐ x ∂dt a b, 0 ≤ v x) :
    MonotoneOn u (Icc a b) := by
  intro s hs t ht hst
  rw [← sub_nonneg,← (hu.restrict hs.1 ht.2).change hst]
  exact integral_nonneg_of_ae (ae_mono (dt_mono hs.1 ht.2) hv)

theorem integrate_le (hu : Primitive a b u v) (hw : Primitive a b w h)
    (h₀ : u a ≤ w a) (hle : ∀ᵐ x ∂dt a b, v x ≤ h x) :
    ∀ t ∈ Icc a b, u t ≤ w t := by
  intro t ht
  rw [hu.2 t ht,hw.2 t ht]
  have hi := dt_mono (le_refl a) ht.2
  exact add_le_add h₀ (integral_mono_ae (hu.1.mono_measure hi) (hw.1.mono_measure hi)
    (ae_mono hi hle))

theorem integral_zero (hu : Primitive a b u v) (h₀ : u a = 0)
    (h : ∀ᵐ x ∂dt a b, v x = 0) : EqOn u 0 (Icc a b) := by
  intro t ht
  rw [hu.2 t ht,integral_congr_ae (ae_mono (dt_mono le_rfl ht.2) h)]
  simp [h₀]

theorem exp_weight (a b k : ℝ) (ha : a ≤ b) :
    Primitive a b (fun t => Real.exp (k*t)) (fun t => Real.exp (k*t)*k) := by
  refine Primitive.of_deriv_all (by fun_prop) (fun x => ?_) ha
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).exp

theorem gronwall_zero (hu : ContinuousOn u (Icc a b)) (hk : 0 ≤ k)
    (h : ∀ t ∈ Icc a b, u t ≤ k * ∫ x, u x ∂dt a t) :
    ∀ t ∈ Icc a b, u t ≤ 0 := by
  intro t ht
  have ha := ht.1.trans ht.2
  have hi := Primitive.integral (show Integrable u (dt a b) from hu.integrableOn_Icc) 0
  have he := (exp_weight a b (-k) ha).prod hi ha
  have hn := increasing he.neg (by
    filter_upwards [dt_ae_closed a b] with x hx
    simp only [zero_add,neg_nonneg]
    linarith only [mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos (-k*x)).le])
  have hm := hn (left_mem_Icc.mpr ha) ht ht.1
  simp only [dt_same,integral_zero_measure,zero_add,mul_zero,neg_le_neg_iff] at hm
  exact (h t ht).trans (mul_nonpos_of_nonneg_of_nonpos hk
    (nonpos_of_mul_nonpos_right hm (Real.exp_pos _)))

def loss (x : ℝ) := max 0 (-x)

theorem loss_nonneg (x : ℝ) : 0 ≤ loss x := le_max_left _ _

theorem loss_le (x : ℝ) : -x ≤ loss x := le_max_right _ _

theorem loss_cont (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (fun t => loss (u t)) (Icc a b) := continuousOn_const.sup hu.neg

theorem loss_estimate (hu : Primitive a b u v) (h₀ : 0 ≤ u a)
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hk : 0 ≤ k) (h : ∀ᵐ x ∂dt a b, -v x ≤ k*f x) :
    ∀ t ∈ Icc a b, loss (u t) ≤ k * ∫ x, f x ∂dt a t := by
  have hi : Integrable f (dt a b) := hf.integrableOn_Icc
  intro t ht
  have he := dt_mono (le_refl a) ht.2
  apply max_le
  · exact mul_nonneg hk (integral_nonneg_of_ae (ae_mono he
      ((dt_ae_closed _ _).mono hpos)))
  rw [hu.2 t ht,← integral_const_mul]
  refine le_trans ?_ (integral_mono_ae (hu.1.neg.mono_measure he)
    ((hi.const_mul k).mono_measure he) (ae_mono he h))
  simp only [Pi.neg_apply,integral_neg]
  linarith only [h₀]

end HeatSelection.Cubic
