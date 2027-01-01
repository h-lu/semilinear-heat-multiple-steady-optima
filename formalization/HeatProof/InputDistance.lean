module

public import HeatProof.BarrierDistance

/-!
# Control distance and the cost of perturbing either steady optimizer
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds.Valid
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b} (h : Valid m w)

variable {x : H g} {y : Path g} {u : Input g} {T : ℝ}


def inputFactor (m : Margin b) (w : D.Well) := 2*(1+b.top^2*w.priceFactor/m.coef)

theorem inputFactor_pos : 0 < inputFactor m w := by
  have := m.coef_pos
  have := w.priceFactor_pos
  unfold inputFactor
  positivity

theorem feedback_diff (x z : H g) : ‖h.fits.feedback x-h.fits.feedback z‖ ≤ b.top*‖x-z‖ := by
  rw [Fits.feedback,Fits.feedback,← map_sub,← map_sub]
  exact (cut_norm (du_le_dx D.hg) _).trans ((fits_pair h.fits).norm _)

theorem input_near (x : H g) (u : U g) :
    ∃ c : U g, (c = w.b ∨ c = 0) ∧ ‖u-c‖^2 ≤ inputFactor m w*h.charge x u := by
  obtain ⟨z,hz,he⟩ := w.nearest x
  refine ⟨h.fits.feedback z,?_,?_⟩
  · rcases hz with rfl|rfl
    · exact Or.inl h.fits.feedback_a
    exact Or.inr h.fits.feedback_zero
  have h₁ := add_norm_sq (u-h.fits.feedback x) (h.fits.feedback x-h.fits.feedback z)
  rw [sub_add_sub_cancel] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h.feedback_diff x z) 2
  rw [mul_pow] at h₂
  have h₃ : ‖u-h.fits.feedback x‖^2 ≤ h.charge x u :=
    le_add_of_nonneg_right (mul_nonneg m.coef_pos.le (w.barrier_nn _))
  have h₄ : w.barrier x ≤ h.charge x u/m.coef :=
    (le_div_iff₀' m.coef_pos).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have hi := mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left h₄ w.priceFactor_pos.le)) (sq_nonneg b.top)
  rw [← mul_assoc,← mul_div_assoc,← div_mul_eq_mul_div] at hi
  unfold inputFactor
  linarith only [h₁,h₂,h₃,hi]

theorem perturb {c : U g} (hc : c = w.b ∨ c = 0) (x : H g) (u : U g)
    (hd : 2*‖u-c‖ ≤ w.d) : ‖u-c‖^2 ≤ inputFactor m w*h.charge x u := by
  obtain ⟨v,hv,he⟩ := h.input_near x u
  apply le_trans _ he
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases hh : c = v
  · rw [hh]
  have ht : ‖c-v‖ = w.d := by
    rcases hc with rfl|rfl <;> rcases hv with rfl|rfl <;>
      first | exact (hh rfl).elim | simp [Well.d]
  have h₁ := norm_sub_le_norm_sub_add_norm_sub c u v
  rw [norm_sub_rev c u,ht] at h₁
  linarith only [h₁,hd]

end Datum.Bounds.Valid
end HeatSelection.Switch
