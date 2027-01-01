module

public import HeatProof.BoundaryForm

/-!
# The initial trace and the perturbation terms in the mixed form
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
variable {D : Datum g} {H₀ K c α C : ℝ} {J X Y F : E g}

namespace Bounds
variable (b : Bounds D) {A M : ℝ}


def leftCost (A : ℝ) := 1+4*(readSize D)^2*‖D.P‖^2+A^2+A*b.top

theorem flux_initial (ha : 0 ≤ A) (X : E g) :
    ‖X‖^2 ≤ b.flux A X X + b.leftCost A*‖X.1‖^2 := by
  have h₁ := (real_inner_le_norm X.1 (b.refPair.Q X.1)).trans (mul_le_mul_of_nonneg_left
    (b.refPair.norm X.1) (norm_nonneg _))
  have h₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm X.1 X.2)) ha
  have h₃ := add_norm_sq (D.transverse X).2 (D.read X • D.P)
  rw [show (D.transverse X).2+D.read X • D.P=X.2 by
    rw [D.transverse_eq,Prod.snd_sub,Prod.smul_snd,axisPair,sub_add_cancel]] at h₃
  have h₄ : ‖X‖^2 ≤ ‖X.1‖^2+‖X.2‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖X.1‖ ‖X.2‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h];exact le_add_of_nonneg_right (sq_nonneg _)
  rw [b.flux_apply,inner_sub_right,real_inner_self_eq_norm_sq,leftCost]
  linarith only [h₂,h₃,h₄,axis_bound D X,mul_le_mul_of_nonneg_left h₁ ha,
    sq_nonneg (A*‖X.1‖-‖X.2‖),sq_nonneg (A*‖X.1‖),sq_nonneg ‖X.2‖]

theorem sector_cost (h : Sector H₀ ε X F) :
    ‖F‖^2 ≤ 2*H₀*b.deficit X F +
      (1+14*H₀^2+2*H₀*(1+2*b.top))*ε*‖X‖^2 := by
  have hn : 0 ≤ 2*H₀ := by linarith only [h.large]
  have h₁ := (neg_le_abs _).trans ((abs_real_inner_le_norm X.2 F.1).trans
    (mul_le_mul (norm_snd_le X) h.state (norm_nonneg _) (norm_nonneg _)))
  have h₂ := (real_inner_le_norm (b.refPair.Q X.1) F.1).trans
    (mul_le_mul ((b.refPair.norm _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le X) b.top_pos.le)) h.state
        (norm_nonneg _) (mul_nonneg b.top_pos.le (norm_nonneg _)))
  rw [deficit]
  linarith only [h.pairing,mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_left h₂ hn]

theorem transverse_cost (D : Datum g) (X F : E g) :
    -8*⟪(D.transverse X).2,(D.transverse F).2⟫_ℝ ≤
      2*‖(D.transverse X).2‖^2+8*‖D.transverse‖^2*‖F‖^2 := by
  have he := (neg_le_abs _).trans ((abs_real_inner_le_norm (D.transverse X).2
    (D.transverse F).2).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans
      (D.transverse.le_opNorm F)) (norm_nonneg _)))
  linarith only [he,sq_nonneg (‖(D.transverse X).2‖-2*‖D.transverse‖*‖F‖)]

theorem read_cost (h : Graph D.ref X Y) (F : E g) :
    (D.read (Y+F))^2 ≤ 2*(readSize D)^2*b.deficit X Y+2*‖D.read‖^2*‖F‖^2 := by
  have hi := pow_le_pow_left₀ (norm_nonneg _) (D.read.le_opNorm F) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hi
  rw [map_add]
  have ht : (D.read Y)^2 ≤ (readSize D)^2*b.deficit X Y := b.read_sq h
  linarith only [hi,ht,sq_nonneg (D.read Y-D.read F)]

end Bounds
end Datum
end HeatSelection.Switch
