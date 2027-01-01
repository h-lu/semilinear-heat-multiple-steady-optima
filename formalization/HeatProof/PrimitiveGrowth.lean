module

public import HeatProof.FullFast

/-!
# Growth estimates for scalar increments in either time direction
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

variable {δ M K : ℝ} {u v p q : ℝ → ℝ}


theorem right_increment {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : ℝ → B} (hδ : 0 < δ) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hx : ∀ r ∈ Icc 0 t, ‖x r‖ ≤ R * Real.exp (δ*r)) :
    ‖∫ r in (0:ℝ)..t, x r‖ ≤ R/δ * Real.exp (δ*t) := by
  have hc : Continuous (fun r => R/δ*(Real.exp (δ*r)*δ)) := by fun_prop
  apply (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall
    (fun r hr => (hx r (Ioc_subset_Icc_self hr)).trans
      (show R * Real.exp (δ*r) ≤ R/δ*(Real.exp (δ*r)*δ) by
        exact le_of_eq (by field_simp)))) (hc.intervalIntegrable _ _)).trans
  rw [← dt_integral ht,integral_const_mul,dt_integral_exp ht]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hR hδ.le)

theorem both_increments {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : ℝ → B} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hx : ∀ r ∈ uIcc 0 t, ‖x r‖ ≤ R * Real.exp (δ*|r|)) :
    ‖∫ r in (0:ℝ)..t, x r‖ ≤ R/δ * Real.exp (δ*|t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    rw [uIcc_of_le ht] at hx
    apply right_increment hδ hR ht
    intro r hr
    simpa only [abs_of_nonneg hr.1] using hx r hr
  · rw [abs_of_nonpos ht]
    rw [uIcc_of_ge ht] at hx
    have hh := right_increment (x := fun r => x (-r)) hδ hR (neg_nonneg.mpr ht)
      (by intro r hr
          have he := hx (-r) ⟨by linarith only [hr.2],neg_nonpos.mpr hr.1⟩
          simpa only [abs_neg,abs_of_nonneg hr.1] using he)
    rwa [intervalIntegral.integral_comp_neg,neg_neg,neg_zero,intervalIntegral.integral_symm,norm_neg] at hh

def initial_integral (a : ℝ) (u : ℝ → ℝ) : ℝ → ℝ := fun t => a+∫ r in (0:ℝ)..t, u r

theorem initial_bound (a : ℝ) (hδ : 0 < δ) (hu : ExpBound δ R u) :
    ExpBound δ (‖a‖+R/δ) (initial_integral a u) := by
  intro t
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (mul_nonneg hδ.le (abs_nonneg _))))
    (both_increments hδ hu.nonneg (fun r _ => hu r)))

theorem initial_cont (a : ℝ) (h : Continuous u) :
    Continuous (initial_integral a u) := by
  apply continuous_const.add
  exact continuous_iff_continuousAt.mpr fun t => (intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).continuousAt

theorem initial_diff (c s t : ℝ) (h : Continuous u) :
    initial_integral c u t-initial_integral c u s = ∫ r in s..t, u r := by
  have he := intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (μ := volume) (0:ℝ) s)
    (h.intervalIntegrable s t)
  unfold initial_integral
  rw [← he]
  ring

end Spectral
end HeatSelection.Switch
