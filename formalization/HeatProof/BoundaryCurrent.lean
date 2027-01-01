module

public import HeatProof.BoundaryDissipation

/-!
# A single choice of form and constants before the small parameters and horizon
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


structure Current (D : Datum g) (K : ℝ) where
  form : Form g
  C : ℝ
  large : 1 ≤ C
  size : ∀ X, |form X X| ≤ C*‖X‖*‖D.transverse X‖
  initial : ∀ X, ‖X‖^2 ≤ form X X + C*‖X.1‖^2
  terminal : ∀ ⦃X⦄, X.2 = 0 → form X X ≤ 0
  rate : ∀ ⦃ε X Y F⦄, Graph D.ref X (Y-F) → Sector (Well.span D K) ε X F →
    ‖D.transverse X‖^2 + ‖F‖^2 + (D.read Y)^2 ≤ rateForm form X Y + C*ε*‖X‖^2

open Bounds

theorem current (D : Datum g) (hk : 0 ≤ K) : Nonempty (Current D K) := by
  obtain ⟨b⟩ := D.bounds
  obtain ⟨R,hr,he⟩ := b.flux_reference
  let H₀ := Well.span D K
  have hl : 1 ≤ H₀ := Well.span_large D hk
  have hp : 0 < 2*H₀ := by linarith only [hl]
  let M := max (1+8*‖D.transverse‖^2+2*‖D.read‖^2)
    (max (R/(2*H₀)) ((4*(readSize D)^2*‖D.P‖^2 / b.bottom)/(2*H₀)))
  let A := M*(2*H₀)
  have ha : R ≤ A := (div_le_iff₀ hp).mp ((le_max_left _ _).trans (le_max_right _ _))
  have ha' := hr.le.trans ha
  have hb : 4*(readSize D)^2*‖D.P‖^2 ≤ A*b.bottom :=
    (div_le_iff₀ b.low_pos).mp
      ((div_le_iff₀ hp).mp ((le_max_right _ _).trans (le_max_right _ _)))
  let C := max (max 1 ‖b.flux A‖) (max (b.leftCost A) (b.leakage H₀ M))
  have h₁ : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : ‖b.flux A‖ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : b.leftCost A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : b.leakage H₀ M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨b.flux A,C,h₁,fun X => (b.flux_size A X).trans ?_,
    fun X => (b.flux_initial ha' X).trans ?_,fun _ hx => b.flux_terminal ha' hb hx,?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)) (norm_nonneg _)
  · exact add_le_add_right (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) _
  intro ε X Y F h hf
  exact (b.flux_forced h hf (show _ ≤ M from le_max_left _ _) (he ha h)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hf.pos.le)
      (sq_nonneg _)) _)

end Datum
end HeatSelection.Switch
