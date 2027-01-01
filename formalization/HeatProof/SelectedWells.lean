module

public import HeatProof.PriceAttainment

/-!
# Simultaneous tuning of the wells, frequency tests and directed prices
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


include o in
theorem two_wells (hp : ∃ k, 0 ≤ k ∧ k < K₀ ∧ BoundedBy w.a k)
    (hl : Nearest w.task w.a (w.rate true)) (hr : Nearest w.task 0 (w.rate false)) :
    TwoWells w.task K₀ w.tuning := by
  obtain ⟨W,hw⟩ := w.model.has_correction
  have hv := o.h.valid
  have he := o.forward_price hw o.a_bound
  exact ⟨w.model,w.l_pos,w.a_ne,hv.fits.negative,hp,hv.wells_eq,⟨w.b,hv.optima_eq⟩,
    hv.both.1,hv.both.2,hl,hr,hv.mean,hv.critical_eq,he,hv.score_reverse hw he⟩

theorem admitted (hk : 0 < K₀) : K₀ < enlarged K₀ := by unfold enlarged;linarith only [hk]

theorem initial_attains (hk : 0 < K₀) (o : P.Oriented A w) : Attains w.task 0 := by
  obtain ⟨W,hl⟩ := w.model.has_correction
  apply (o.attainment hl (admitted hk) ?_).mpr
  · rw [o.sigma_zero]
    exact neg_neg_of_pos w.d_pos
  filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ hξ
  rw [hξ,Pi.zero_apply,abs_zero]
  exact hk.le

end Oriented
end Settings

open Settings

theorem selection_data (D : Datum g) {K₀ : ℝ} (hk : 0 < K₀) :
    ∃ (P : D.Settings (enlarged K₀)) (A : ℝ), 0 < A ∧
      ForSmall (D := D) (fun w => P.Oriented A w ∧ TwoWells w.task K₀ w.tuning) := by
  have he : 1 ≤ enlarged K₀ := by unfold enlarged;linarith only [hk]
  obtain ⟨P,hp⟩ := exists_settings D (zero_le_one.trans he)
  obtain ⟨A,hA,ho⟩ := P.oriented he hp
  obtain ⟨e,he,hh⟩ := ho.and ((D.negative_small hk).and
    ((D.nearest_small true).and (D.nearest_small false)))
  refine ⟨P,A,hA,e,he,fun w hw => ?_⟩
  obtain ⟨o,⟨_,hb⟩,ha,hz⟩ := hh w hw
  exact ⟨o,o.two_wells hb ha hz⟩

end Datum
end HeatSelection.Switch
