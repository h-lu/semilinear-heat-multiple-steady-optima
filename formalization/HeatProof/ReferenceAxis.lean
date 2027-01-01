module

public import HeatProof.ReferenceDefect

/-!
# Imaginary spectrum and sign of the generalized vector at coalescence
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral

namespace Datum
variable (D : Datum g) {X Y Z F : E g} {V : Mat g} {r s t : ℝ}


variable {D}

theorem imaginary_kernel (h : EigenPair D.ref 0 r X Y) :
    (∃ c : ℝ, X = c • D.axisPair) ∧ ∃ c : ℝ, Y = c • D.axisPair := by
  obtain ⟨b⟩ := D.bounds
  obtain ⟨hx,hy⟩ := h
  simp only [zero_smul,zero_sub,zero_add] at hx hy
  have hh : b.deficit X (-(r • Y))+b.deficit Y (r • X) = 0 := by
    simp only [Bounds.deficit,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,
      inner_neg_right,real_inner_smul_right]
    rw [b.refPair.diag.symm,real_inner_comm X.1 Y.2,real_inner_comm X.2 Y.1,
      real_inner_comm (b.refPair.Q Y.1) X.1]
    ring
  by_cases hr : r = 0
  · rw [hr,zero_smul,neg_zero] at hx
    rw [hr,zero_smul] at hy
    exact ⟨reference_kernel hx,reference_kernel hy⟩
  have ha := b.null hx (by linarith only [hh,b.nonnegative hy])
  have hb := b.null hy (by linarith only [hh,b.nonnegative hx])
  rw [Prod.fst_neg,Prod.smul_fst,neg_eq_zero,smul_eq_zero] at ha
  rw [Prod.smul_fst,smul_eq_zero] at hb
  have hx₁ := hb.resolve_left hr
  have hy₁ := ha.resolve_left hr
  have he := second_eq hx
  have hf := second_eq hy
  simp only [Prod.snd_neg,Prod.smul_snd,hx₁,hy₁,map_zero,zero_add,
    ContinuousLinearMap.id_apply,sub_neg_eq_add] at he hf
  have h₁ := he.energy D.hg
  have h₂ := hf.energy D.hg
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h₁
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm] at h₂
  have hg := HeatSelection.gap_pos D.hg
  have ht : ‖X.2‖^2+‖Y.2‖^2 ≤ 0 := by
    linarith only [h₁,h₂,mul_nonneg hg.le (sq_nonneg ‖X.2‖),mul_nonneg hg.le (sq_nonneg ‖Y.2‖)]
  have hi := norm_eq_zero.mp (sq_eq_zero_iff.mp (((le_add_of_nonneg_right (sq_nonneg _)).trans
    ht).antisymm (sq_nonneg _)))
  have hj := norm_eq_zero.mp (sq_eq_zero_iff.mp (((le_add_of_nonneg_left (sq_nonneg _)).trans
    ht).antisymm (sq_nonneg _)))
  exact ⟨⟨0,by rw [zero_smul]; exact Prod.ext hx₁ hi⟩,
    ⟨0,by rw [zero_smul]; exact Prod.ext hy₁ hj⟩⟩

theorem generalized_pos (h : Graph D.ref F D.axisPair) : 0 < symp D.axisPair F := by
  obtain ⟨b⟩ := D.bounds
  have he : b.deficit F D.axisPair = symp D.axisPair F := by
    change ⟪F.1,D.P⟫_ℝ + ⟪F.2,D.Y⟫_ℝ - 2*⟪b.refPair.Q F.1,D.Y⟫_ℝ =
      ⟪D.Y,F.2⟫_ℝ - ⟪D.P,F.1⟫_ℝ
    rw [b.refPair.diag.symm,b.refPair.apply,real_inner_comm F.2,real_inner_comm F.1 D.P]
    ring
  exact lt_of_not_ge fun hh => D.Y_ne (b.null h (he.le.trans hh))

end Datum
end HeatSelection.Switch
