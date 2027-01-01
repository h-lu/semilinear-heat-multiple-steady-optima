module

public import HeatProof.WellBarrier

/-!
# Exactly two global steady minimizers as state and control pairs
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


include h

theorem steady {x : H g} {u : U g} (hs : Steady (D.task w.ε w.β) x u) :
    ‖u-h.fits.feedback x‖^2 + m.coef*w.barrier x ≤
      2*(running (D.task w.ε w.β) x u - running (D.task w.ε w.β) 0 0) := by
  have he := h.bound (x := x) (u := u) (f := 0) (by
    rw [sub_zero]; exact (steady_iff_drift D.hg).mp hs)
  rw [inner_zero_right,mul_zero,sub_zero,D.psi_eq] at he
  rw [w.range.price hs]
  exact he

theorem only {x : H g} {u : U g} (hs : (x,u) ∈ optima (D.task w.ε w.β)) :
    (x,u) = (w.a,w.b) ∨ (x,u) = (0,0) := by
  have ht := h.steady hs.1
  have h₀ := hs.2 _ _ w.range.zero.1
  have hh : w.barrier x ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ m.coef_pos
    change running _ x u ≤ running _ 0 0 at h₀
    linarith only [ht,h₀,sq_nonneg ‖u-h.fits.feedback x‖]
  rcases w.barrier_null hh with rfl|rfl
  · exact Or.inl (Prod.ext rfl (hs.1.input_unique w.triple.1.1 D.hg))
  exact Or.inr (Prod.ext rfl (hs.1.input_unique w.range.zero.1 D.hg))

theorem optima_eq : optima (D.task w.ε w.β) = {(w.a,w.b), (0,0)} := by
  ext p
  constructor
  · obtain ⟨x,u⟩ := p
    exact h.only
  rintro (rfl|hp)
  · exact w.triple.1
  rw [show p = _ from hp]
  exact w.range.zero

theorem wells_eq : wells (D.task w.ε w.β) = {w.a,0} := by
  rw [wells,h.optima_eq,image_insert_eq,image_singleton]

end Datum.Bounds.Valid
end HeatSelection.Switch
