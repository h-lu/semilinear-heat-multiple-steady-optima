module

public import HeatProof.MarginLimit

/-!
# Positive two-well barrier for the exact running cost
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Well
variable {D : Datum g} (w : D.Well)


def land (z : ℝ) := min ((z*(z-w.d))^2) (z^2)

theorem land_nn (z : ℝ) : 0 ≤ w.land z := le_min (sq_nonneg _) (sq_nonneg _)

def barrier (x : H g) := w.land (w.coord x) + ‖w.off x‖^2

theorem barrier_nn (x : H g) : 0 ≤ w.barrier x := add_nonneg (w.land_nn _) (sq_nonneg _)

theorem barrier_null {x : H g} (h : w.barrier x ≤ 0) : x = w.a ∨ x = 0 := by
  have hh : ‖w.off x‖^2 ≤ 0 := (le_add_of_nonneg_left (w.land_nn _)).trans h
  have ho : w.off x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hh.antisymm (sq_nonneg _)))
  have hz : w.land (w.coord x) ≤ 0 := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  have he := w.split x
  rw [ho,zero_add] at he
  have hi : w.coord x = 0 ∨ w.coord x = w.d := by
    rcases min_le_iff.mp hz with hl|hl
    · simpa only [mul_eq_zero,sub_eq_zero] using sq_eq_zero_iff.mp (hl.antisymm (sq_nonneg _))
    exact Or.inl (sq_eq_zero_iff.mp (hl.antisymm (sq_nonneg _)))
  rcases hi with h₁|h₁
  · right; rwa [h₁,zero_smul,eq_comm] at he
  left; rwa [h₁,w.unscale_a,eq_comm] at he

end Datum.Well

namespace Datum.Bounds
open Fits
variable {D : Datum g} {b : Bounds D} {w : D.Well} {m : Margin b}

theorem Margin.Good.lower (hg : m.Good w) (h : b.Fits w) (x : H g) :
    m.coef * w.barrier x ≤ lateral b * ‖w.off x‖^2 + w.loss x := by
  unfold Well.barrier
  rcases le_total |w.coord x| m.δ with hz|hz
  · have hh := h.small x hz hg.size_le m.local_size hg.err
    have hl := mul_le_mul (show w.land (w.coord x) ≤ _ from min_le_left _ _) hg.near
      m.coef_pos.le (sq_nonneg _)
    linarith only [hh,hl,mul_le_mul_of_nonneg_right m.transverse (sq_nonneg ‖w.off x‖)]
  have hh := h.large x m.d_pos hz m.a_pos.le m.a_small
  have hl := mul_le_mul (show w.land (w.coord x) ≤ _ from min_le_right _ _) hg.far
    m.coef_pos.le (sq_nonneg _)
  linarith only [hh,hl,mul_le_mul_of_nonneg_right hg.cost (sq_nonneg ‖w.off x‖)]

structure Valid (m : Margin b) (w : D.Well) : Prop where
  fits : b.Fits w
  stable : fits.Stable
  good : m.Good w

theorem valid_small (m : Margin b) : ForSmall (Valid m) := by
  obtain ⟨δ,hδ,he⟩ := (stable_small b).and m.small_good
  refine ⟨δ,hδ,fun w hw => ?_⟩
  obtain ⟨⟨h,hs⟩,hg⟩ := he w hw
  exact ⟨h,hs,hg⟩

theorem Valid.bound (h : Valid m w) {x f : H g} {u : U g}
    (hd : Drift (D.task w.ε w.β) x (inject D.hg u - f)) :
    ‖u-h.fits.feedback x‖^2 + m.coef*w.barrier x ≤
      2*psi D.test w.β w.l x u - 2*⟪h.fits.Q x,f⟫_ℝ := by
  linarith only [h.stable.completion hd,h.good.lower h.fits x]

end Datum.Bounds
end HeatSelection.Switch
