module

public import HeatProof.ReverseBuffer

/-!
# Order inequalities with a uniform error for normalized differences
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
variable {D : Datum g} {x y : H g} {Z F G : E g} {s r t c a b k d : ℝ}
    {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


structure Defect (D : Datum g) (S : Set ℝ) (Y R f j : Path g) (e : ℝ) : Prop where
  state : Forward S Y f
  price : Reverse S R j
  cap : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, BoundedBy (Y t) C
  control : ∀ t ∈ S, inside D.hg (R t) ≤ f t + e • ones g
  feedback : ∀ t ∈ S, D.lower_source (Y t) (j t + e • ones g)

theorem unit_nonneg (g : Geometry) : 0 ≤ ones g := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [ones_ae (g := g)] with ξ he using he.ge.trans' zero_le_one

theorem unit_upper {M : ℝ} (hx : BoundedBy x M) : x ≤ M • ones g := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [hx,Lp.coeFn_smul M (ones g),ones_ae (g := g)] with ξ hu he hh
  rw [he,Pi.smul_apply,smul_eq_mul,hh,mul_one]
  exact (le_abs_self _).trans hu

theorem lower_source.mono {x' y' : H g} (h : D.lower_source x y) (hx : x' ≤ x)
    (hy : y ≤ y') : D.lower_source x' y' := by
  filter_upwards [h,(Lp.coeFn_le _ _).mpr hx,(Lp.coeFn_le _ _).mpr hy] with ξ hj ha hb
  exact (mul_le_mul_of_nonneg_left (min_le_min ha le_rfl)
    (mul_nonneg D.threshold_pos.le (D.pos ξ))).trans (hj.trans hb)

theorem lower_source.bound {C : ℝ} (h : D.lower_source x y) (hc : 0 ≤ C)
    (hx : BoundedBy x C) (ha : 0 < a) (hm : ∀ᵐ ξ ∂dx g, D.N ξ ≠ 0 → a ≤ D.Y ξ) :
    -(C/a) • (D.threshold • D.mulN D.Y) ≤ y := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [h,hx,hm,Lp.coeFn_smul (-(C/a)) (D.threshold • D.mulN D.Y),
    Lp.coeFn_smul D.threshold (D.mulN D.Y),D.mulN_ae D.Y] with ξ hj hx hm h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,Pi.smul_apply,smul_eq_mul,h₃]
  by_cases hn : D.N ξ = 0
  · simpa only [hn,mul_zero,zero_mul] using hj
  have hv := mul_le_mul_of_nonneg_left (hm hn) (div_nonneg hc ha.le)
  rw [div_mul_cancel₀ _ ha.ne'] at hv
  have hl := mul_le_mul_of_nonneg_left
    (le_min ((neg_le_neg hv).trans (abs_le.mp hx).1) (neg_nonpos.mpr (hc.trans hv)))
    (mul_nonneg D.threshold_pos.le (D.pos ξ))
  linarith only [hl,hj]

namespace Defect
variable {e e' : ℝ} (h : D.Defect S Y R f j e)
include h

theorem mono (he : e ≤ e') : D.Defect S Y R f j e' :=
  ⟨h.state,h.price,h.cap,fun t ht => (h.control t ht).trans (add_le_add le_rfl
    (scale_mono (unit_nonneg g) he)),fun t ht => (h.feedback t ht).mono le_rfl
      (add_le_add le_rfl (scale_mono (unit_nonneg g) he))⟩

theorem floor : ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ S,
    -c • (D.threshold • D.mulN D.Y) ≤ j t + e • ones g := by
  obtain ⟨C,hC,hu⟩ := h.cap
  obtain ⟨a,ha,hm⟩ := D.on_bump
  exact ⟨_,div_nonneg hC ha.le,fun t ht => (h.feedback t ht).bound hC (hu t ht) ha hm⟩

end Defect
end Datum
end HeatSelection.Switch
