module

public import HeatProof.WallDomination

/-!
# Cooperative inequalities for the state and the reversed adjoint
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

variable {S I : Set ℝ} {Y R f j u v : Path g} {p : Mode g}


def lower_source (D : Datum g) (x j : H g) :=
  ∀ᵐ ξ ∂dx g, D.threshold*D.N ξ*min (x ξ) 0 ≤ j ξ

theorem lower_source.floor (h : D.lower_source x y) (hc : 0 ≤ c) (hx : -c • D.Y ≤ x) :
    -c • (D.threshold • D.mulN D.Y) ≤ y := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [h,(Lp.coeFn_le _ _).mpr hx,Lp.coeFn_smul (-c) D.Y,D.Y_pos,
    Lp.coeFn_smul (-c) (D.threshold • D.mulN D.Y),Lp.coeFn_smul D.threshold (D.mulN D.Y),
    D.mulN_ae D.Y] with ξ hj he h₁ hp h₂ h₃ h₄
  rw [h₁,Pi.smul_apply,smul_eq_mul] at he
  rw [h₂,Pi.smul_apply,smul_eq_mul,h₃,Pi.smul_apply,smul_eq_mul,h₄]
  have hl := mul_le_mul_of_nonneg_left (le_min he (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hc) hp.le)) (mul_nonneg D.threshold_pos.le (D.pos ξ))
  linarith only [hl,hj]

theorem lower_source.add {z l : H g} (h : D.lower_source x y) (hz : 0 ≤ z)
    (hl : D.threshold • D.mulN z ≤ l) : D.lower_source (x+z) (y+l) := by
  filter_upwards [h,(Lp.coeFn_nonneg _).mpr hz,(Lp.coeFn_le _ _).mpr hl,
    Lp.coeFn_smul D.threshold (D.mulN z),D.mulN_ae z,Lp.coeFn_add x z,Lp.coeFn_add y l]
    with ξ hj hp he h₁ h₂ h₃ h₄
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,← mul_assoc] at he
  rw [h₃,h₄,Pi.add_apply,Pi.add_apply]
  have hm : min (x ξ+z ξ) 0 ≤ min (x ξ) 0+z ξ := by
    rw [← min_add_add_right]
    exact min_le_min le_rfl (le_add_of_nonneg_right hp)
  apply (mul_le_mul_of_nonneg_left hm (mul_nonneg D.threshold_pos.le (D.pos ξ))).trans
  rw [mul_add]
  exact add_le_add hj he

structure Cooperative (D : Datum g) (S : Set ℝ) (Y R f j : Path g) : Prop where
  state : Forward S Y f
  price : Reverse S R j
  control : ∀ r ∈ S, inside D.hg (R r) ≤ f r
  feedback : ∀ r ∈ S, D.lower_source (Y r) (j r)

theorem forward_order (hg : Allowed g) (h : Forward S Y f) (e : Forward S u v)
    (hi : Icc s t ⊆ S) (ht : s ≤ t) (hs : Y s ≤ u s)
    (hf : ∀ r ∈ Icc s t, f r ≤ v r) : Y t ≤ u t := by
  have hh := (h hi ht).monotone hg (e hi ht) hs (fun r hr => hf _ (offset_range ht r hr))
  simpa only [offset,add_sub_cancel] using hh

theorem reverse_order (hg : Allowed g) (h : Reverse S R j) (e : Reverse S u v)
    (hi : Icc s t ⊆ S) (ht : s ≤ t) (hs : R t ≤ u t)
    (hf : ∀ r ∈ Icc s t, j r ≤ v r) : R s ≤ u s := by
  have hh := (h hi ht).monotone hg (e hi ht) hs (fun r hr =>
    hf (t-r) ⟨by linarith only [hr.2],sub_le_self _ hr.1⟩)
  simpa only [backwards,sub_sub_cancel] using hh

end Datum
end HeatSelection.Switch
