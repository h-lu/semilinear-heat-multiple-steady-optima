module

public import HeatProof.ThresholdOrder

/-!
# Two-sided slope bounds with one argument at a level on the line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
open Prepared
namespace Oriented
variable {K₀ A B s t c r : ℝ} {u v : H g} {P : Settings D (enlarged K₀)}
    (o : P.Oriented A w)


def change (P : Settings D (enlarged K₀)) (A : ℝ) := min A (P.R/4 / (2*width K₀))

theorem change_pos (P : Settings D (enlarged K₀)) (hk : 0 < K₀) (ha : 0 < A) :
    0 < change P A :=
  lt_min ha (by have := P.rpos; have := width_pos hk; positivity)

theorem distance_bound (hu : u ∈ centered g K₀) (hs : s ∈ band K₀) (ht : t ∈ band K₀)
    (h₁ : |o.response u s| ≤ P.R/2) (h₂ : |o.response u t| ≤ P.R/2) :
    A*|t-s| ≤ |o.response u t-o.response u s| := by
  rcases lt_trichotomy s t with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h),mul_comm]
    exact o.separation o.distinguishes (shifted_bound hu ht) (shifted_bound hu hs)
      (sub_pos.mpr h) (shift_gap u P.cone_large h) h₂ h₁
  · simp only [h,sub_self,abs_zero,mul_zero,le_refl]
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h),mul_comm,abs_sub_comm]
  exact o.separation o.distinguishes (shifted_bound hu hs) (shifted_bound hu ht)
    (sub_pos.mpr h) (shift_gap u P.cone_large h) h₁ h₂

theorem slope_lower (hk : 0 < K₀) (hu : u ∈ centered g K₀)
    (hs : s ∈ band K₀) (ht : t ∈ band K₀) (h₁ : o.response u s ∈ Icc (-w.d) 0) :
    change P A*|t-s| ≤ |o.response u t-o.response u s| := by
  have hp := change_pos P hk o.slope_pos
  have hh : |o.response u s| ≤ P.R/4 := by
    rw [abs_of_nonpos h₁.2]
    linarith only [h₁.1,o.inner]
  rcases le_or_gt |o.response u t| (P.R/2) with hn|hn
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg (t-s))).trans
      (o.distance_bound hu hs ht (by linarith only [hh,P.rpos]) hn)
  have hw : |t-s| ≤ 2*width K₀ := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr ht) (abs_le.mpr hs))
  have hm : change P A ≤ P.R/4 / (2*width K₀) := min_le_right _ _
  apply (mul_le_mul_of_nonneg_left hw hp.le).trans
  apply ((le_div_iff₀ (mul_pos two_pos (width_pos hk))).mp hm).trans
  linarith only [abs_sub_abs_le_abs_sub (o.response u t) (o.response u s),hh,hn]

theorem slope_upper (hu : u ∈ centered g K₀) (hs : s ∈ band K₀) (ht : t ∈ band K₀) :
    |o.response u t-o.response u s| ≤ (lip P*‖ones g‖)*|t-s| := by
  apply (o.sigma_bound (shifted_bound hu ht) (shifted_bound hu hs)).trans_eq
  rw [shiftBy,shiftBy,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
  ring

theorem lateral (hu : u ∈ centered g K₀) (hv : v ∈ centered g K₀) (hs : s ∈ band K₀) :
    |o.response u s-o.response v s| ≤ lip P*‖u-v‖ := by
  apply (o.sigma_bound (shifted_bound hu hs) (shifted_bound hv hs)).trans_eq
  rw [shiftBy,shiftBy,add_sub_add_right_eq_sub]

end Oriented

end Settings

end Datum
end HeatSelection.Switch
