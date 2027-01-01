module

public import HeatProof.ForcedTraces

/-!
# Two-sided exponential estimate on the infinite-dimensional complement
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


theorem square_sources (r t z R : ℝ) (x : E g)
    (h : ‖x‖ ≤ R*Real.exp (z/2*|r-t|)) :
    ‖x‖^2 ≤ R^2 * Real.exp (z*|r-t|) := by
  have he := pow_le_pow_left₀ (norm_nonneg x) h 2
  rwa [mul_pow,sq (Real.exp _),← Real.exp_add,show z/2*|r-t| + z/2*|r-t| = z*|r-t| by ring] at he

theorem pair_traces (L : D.TraceForms) (hl : ‖L.left‖ ≤ c) (hr : ‖L.right‖ ≤ c)
    (hz : z * c ≤ 1) (hn : 0 < z)
    (h : Arc D.ref S X f) (ho : FastOn D S X) (hs : Icc a b ⊆ S) (ht : t ∈ Icc a b)
    (hf : ∀ r ∈ Icc a b, ‖f r‖ ≤ R*Real.exp (z/2*|r-t|)) :
    ‖X t‖^2 ≤ c*((Real.exp (-z*(t-a))*‖X a‖)^2 + (Real.exp (-z*(b-t))*‖X b‖)^2) +
      (2*c^2/z)*R^2 := by
  have h₁ := trace_left (D := D) (R := R) L.state hl hz hn h ho
    ((Icc_subset_Icc_right ht.2).trans hs) ht.1 (by
      intro r hr
      have he := square_sources _ _ _ _ _ (hf r ⟨hr.1,hr.2.trans ht.2⟩)
      rwa [abs_of_nonpos (sub_nonpos.mpr hr.2),mul_neg,← neg_mul] at he)
  have h₂ := trace_right (D := D) (R := R) L.adjoint hr hz hn h ho
    ((Icc_subset_Icc_left ht.1).trans hs) ht.2 (by
      intro r hr
      have he := square_sources _ _ _ _ _ (hf r ⟨ht.1.trans hr.1,hr.2⟩)
      rwa [abs_of_nonneg (sub_nonneg.mpr hr.1)] at he)
  have hh (s : ℝ) : Real.exp (-2*z*s) = Real.exp (-z*s)^2 := by
    rw [sq,← Real.exp_add];congr 1;ring
  rw [hh] at h₁ h₂
  rw [mul_pow,mul_pow]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,L.sum (X t)]

structure Decay (D : Datum g) where
  k : ℝ
  C : ℝ
  pos : 0 < k
  large : 1 ≤ C
  bound : ∀ ⦃S X f a b t R⦄, Arc D.ref S X f → FastOn D S X →
    Icc a b ⊆ S → t ∈ Icc a b → 0 ≤ R →
    (∀ r ∈ Icc a b, ‖f r‖ ≤ R*Real.exp (k*|r-t|)) →
    ‖X t‖ ≤ C*(Real.exp (-(2*k)*(t-a))*‖X a‖+Real.exp (-(2*k)*(b-t))*‖X b‖+R)

theorem decay_exists (D : Datum g) : Nonempty (Decay D) := by
  obtain ⟨L⟩ := D.forms
  let c := 1+‖L.left‖+‖L.right‖
  have hc : 0 < c := by unfold c;positivity
  have hl : ‖L.left‖ ≤ c := by unfold c;linarith [norm_nonneg L.right]
  have hr : ‖L.right‖ ≤ c := by unfold c;linarith [norm_nonneg L.left]
  let z := c⁻¹
  have hz : 0 < z := inv_pos.mpr hc
  let K := 1+c+2*c^2/z
  have hk : 1 ≤ K := by unfold K; linarith only [hc,show 0 < 2*c^2/z by positivity]
  refine ⟨⟨z/2,K,half_pos hz,hk,?_⟩⟩
  intro S X f a b t R h ho hs ht hR hf
  have hu := pair_traces L hl hr (inv_mul_cancel₀ hc.ne').le hz h ho hs ht hf
  rw [mul_div_cancel₀ z two_ne_zero]
  let x := Real.exp (-z*(t-a))*‖X a‖
  let y := Real.exp (-z*(b-t))*‖X b‖
  have hp : 0 ≤ x := by unfold x; positivity
  have hq : 0 ≤ y := by unfold y; positivity
  have hh : x^2+y^2+R^2 ≤ (x+y+R)^2 := by
    linarith only [mul_nonneg hp hq,mul_nonneg (add_nonneg hp hq) hR]
  have hh' : K ≤ K^2 := by nlinarith only [hk]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hk)
    (add_nonneg (add_nonneg hp hq) hR))).mp
  rw [mul_pow]
  apply hu.trans
  apply le_trans _ (mul_le_mul hh' hh (by positivity) (sq_nonneg _))
  have hm : c ≤ K := by unfold K;linarith only [show 0 < 2*c^2/z by positivity]
  have hn : 2*c^2/z ≤ K := by unfold K;linarith only [hc]
  rw [mul_add K]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

end Spectral
end HeatSelection.Switch
