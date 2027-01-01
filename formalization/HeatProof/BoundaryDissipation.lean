module

public import HeatProof.BoundaryForce

/-!
# Coercivity on differences without a uniform smallness hypothesis on the solutions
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


theorem flux_reference :
    ∃ R : ℝ, 0 < R ∧ ∀ ⦃A : ℝ⦄, R ≤ A → ∀ ⦃X Y : E g⦄, Graph D.ref X Y →
      ‖D.transverse X‖^2 + 2*‖(D.transverse X).2‖^2 +
        2*(readSize D)^2*b.deficit X Y ≤ rateForm (b.flux A) X Y := by
  obtain ⟨k,hk,he⟩ := b.projected_gap
  obtain ⟨C,hc,hf⟩ := b.adjoint_gap
  refine ⟨k⁻¹+4*C+2*(readSize D)^2,by positivity,?_⟩
  intro A ha X Y hh
  have h₁ := mul_le_mul_of_nonneg_right ha (b.nonnegative hh)
  have h₂ := (le_inv_mul_iff₀ hk).mpr (he hh)
  have h₃ : ‖D.transverse X‖^2 ≤ ‖(D.transverse X).1‖^2+‖(D.transverse X).2‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖(D.transverse X).1‖ ‖(D.transverse X).2‖ with h|h
    · rw [max_eq_right h];exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h];exact le_add_of_nonneg_right (sq_nonneg _)
  rw [b.flux_rate]
  linarith only [h₁,h₂,h₃,hf hh,sq_nonneg ‖(D.transverse X).2‖]

def leakage (H₀ M : ℝ) := M*(1+14*H₀^2+2*H₀*(1+2*b.top))

theorem flux_forced (h : Graph D.ref X (Y-F)) (hf : Sector H₀ ε X F)
    (hm : 1+8*‖D.transverse‖^2+2*‖D.read‖^2 ≤ M)
    (hh : ‖D.transverse X‖^2 + 2*‖(D.transverse X).2‖^2 +
        2*(readSize D)^2*b.deficit X (Y-F) ≤ rateForm (b.flux (M*(2*H₀))) X (Y-F)) :
    ‖D.transverse X‖^2 + ‖F‖^2 + (D.read Y)^2 ≤
      rateForm (b.flux (M*(2*H₀))) X Y + b.leakage H₀ M*ε*‖X‖^2 := by
  have hm' : 0 ≤ M := le_trans (by positivity) hm
  have hi := b.read_cost h F
  rw [sub_add_cancel] at hi
  have he : rateForm (b.flux (M*(2*H₀))) X Y =
      rateForm (b.flux (M*(2*H₀))) X (Y-F) +
      M*(2*H₀)*b.deficit X F+8*⟪(D.transverse X).2,(D.transverse F).2⟫_ℝ := by
    rw [b.flux_rate,b.flux_rate,deficit,deficit,deficit,map_sub,Prod.snd_sub,Prod.snd_sub,
      Prod.fst_sub,inner_sub_right,inner_sub_right,inner_sub_right,inner_sub_right]
    ring
  rw [he,leakage]
  linarith only [hh,hi,mul_le_mul_of_nonneg_left (b.sector_cost hf) hm',
    transverse_cost D X F,mul_le_mul_of_nonneg_right hm (sq_nonneg ‖F‖)]

end Bounds
end Datum
end HeatSelection.Switch
