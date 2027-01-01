module

public import HeatProof.VariationTrace

/-!
# Recovering short windows from long bounded variations in either direction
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
variable {D : Datum g} {K T L U C R M a b s t r z l : ℝ} {w : D.Well}
    {X Y F : ℝ → E g} {S I : Set ℝ}

namespace Current
variable (j : Current D K)


variable (h : Variation D K ε S X F) {δ : ℝ}
include h

theorem from_left (hi : Icc s (t+j.spanLength M (δ^2/2)) ⊆ S) (ht : s ≤ t)
    (hm : ∀ r ∈ Icc s (t+j.spanLength M (δ^2/2)), ‖X r‖ ≤ M)
    (hn : 0 ≤ M) (hd : 0 < δ) (he : j.C*ε*M^2*(t+j.spanLength M (δ^2/2)-s) ≤ δ^2/2)
    (hx : j.C*‖(X s).1‖^2 ≤ δ^2) : j.Window ε X F s t M δ := by
  have hp := j.span_pos hn (half_pos (sq_pos_of_pos hd))
  have hj : t ≤ t+j.spanLength M (δ^2/2) := le_add_of_nonneg_right hp.le
  have hε := (h.sector _ (hi (left_mem_Icc.mpr (ht.trans hj)))).pos
  have h₃ := mul_nonneg (mul_nonneg j.pos.le hε.le) (sq_nonneg M)
  refine ⟨h.mono ((Icc_subset_Icc_right hj).trans hi),ht,
    fun _ hr => hm _ (Icc_subset_Icc_right hj hr),?_,?_,?_⟩
  · linarith only [he,sq_nonneg δ,mul_le_mul_of_nonneg_left (sub_le_sub_right hj s) h₃]
  · have h₄ : ‖X s‖^2 ≤ j.B (X s) + j.C*‖(X s).1‖^2 := j.initial _
    linarith only [hx,h₄,sq_nonneg ‖X s‖]
  have h₄ := (j.ends h ((Icc_subset_Icc_left ht).trans hi)
    (fun _ hr => hm _ (Icc_subset_Icc_left ht hr)) hn (half_pos (sq_pos_of_pos hd))
    (by linarith) ((mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) h₃).trans he)).1
  linarith only [h₄]

theorem from_right (hi : Icc (s-j.spanLength M (δ^2/2)) t ⊆ S) (ht : s ≤ t)
    (hm : ∀ r ∈ Icc (s-j.spanLength M (δ^2/2)) t, ‖X r‖ ≤ M)
    (hn : 0 ≤ M) (hd : 0 < δ) (he : j.C*ε*M^2*(t-(s-j.spanLength M (δ^2/2))) ≤ δ^2/2)
    (hx : j.B (X t) ≤ δ^2) : j.Window ε X F s t M δ := by
  have hp := j.span_pos hn (half_pos (sq_pos_of_pos hd))
  have hj : s-j.spanLength M (δ^2/2) ≤ s := sub_le_self _ hp.le
  have hε := (h.sector _ (hi (right_mem_Icc.mpr (hj.trans ht)))).pos
  have h₃ := mul_nonneg (mul_nonneg j.pos.le hε.le) (sq_nonneg M)
  refine ⟨h.mono ((Icc_subset_Icc_left hj).trans hi),ht,
    fun _ hr => hm _ (Icc_subset_Icc_left hj hr),?_,?_,hx⟩
  · linarith only [he,sq_nonneg δ,mul_le_mul_of_nonneg_left (sub_le_sub_left hj t) h₃]
  have h₄ := (j.ends h ((Icc_subset_Icc_right ht).trans hi)
    (fun _ hr => hm _ (Icc_subset_Icc_right ht hr)) hn (half_pos (sq_pos_of_pos hd))
    (by linarith) ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) h₃).trans he)).2
  linarith only [h₄]

end Current

end Datum
end HeatSelection.Switch
