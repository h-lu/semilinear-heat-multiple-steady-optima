module

public import HeatProof.VariationLoad

/-!
# Spatial bounds including the initial end of the window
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


theorem _root_.HeatSelection.LinearHeat.short_spatial {T M C : ℝ}
    (hy : LinearHeat T x f Y) (hg : Allowed g) (ht : T ≤ 1)
    (hc : 0 ≤ C) (hx : BoundedBy x C) (hm : ∀ᵐ r ∂dt 0 T, ‖f r‖ ≤ M) (hM : 0 ≤ M) :
    BoundedBy (Y T) (C+10*M*nashFactor g) := by
  have h₁ := hy.short_upper hg ht hc (Eventually.mono hx fun _ he => (le_abs_self _).trans he) hm hM
  have h₂ := hy.neg.short_upper hg ht hc (by
    filter_upwards [hx,Lp.coeFn_neg x] with ξ hh he
    rw [he,Pi.neg_apply]
    exact (neg_le_abs _).trans hh) (M := M) (by simpa only [Pi.neg_apply,norm_neg]) hM
  filter_upwards [h₁,h₂,Lp.coeFn_neg (Y T)] with ξ hh hl he
  rw [Pi.neg_apply,he,Pi.neg_apply] at hl
  exact abs_le.mpr ⟨neg_le.mp hl,hh⟩

theorem back_cap {M L : ℝ} {X W : ℝ → E g} {V : Mat g} (hh : Arc V S X W)
    (hg : Allowed g) (hi : Icc t (t+1) ⊆ S) (hl : 0 ≤ L)
    (hx : ‖X (t+1)‖ ≤ M) (hf : ∀ r ∈ Icc t (t+1), ‖total V X W r‖ ≤ L) :
    BoundedBy (X t).2 (smoothSize g M L) := by
  have he := hh.backward hg hi (le_add_of_nonneg_right zero_le_one)
  rw [add_sub_cancel_left] at he
  have hb := he.lag_bound hg one_pos le_rfl (M := L) (by
    filter_upwards [dt_ae_closed 0 1] with r hr
    rw [Pi.neg_apply,norm_neg]
    exact (max_le_iff.mp (hf (t+1-r) ⟨by linarith only [hr.2],
      sub_le_self _ hr.1⟩)).2) hl
  simp only [backwards,lastPart,add_sub_cancel_right,fourth_one,mul_one,div_one] at hb
  exact hb.mono (mul_le_mul_of_nonneg_left (add_le_add_left
    (max_le_iff.mp hx).2 _) (nashFactor_pos g).le)

namespace Variation
variable {X W : ℝ → E g} {K M C : ℝ} (h : D.Variation K ε S X W)
include h

def spatialSize (D : Datum g) (K C M : ℝ) := C+smoothSize g M (coefficient D K*M)

theorem spatial (hK : 0 ≤ K) (hi : Icc 0 (b+1) ⊆ S) (hM : 0 ≤ M)
    (hm : ∀ r ∈ Icc 0 (b+1), ‖X r‖ ≤ M)
    (hc : 0 ≤ C) (hx : BoundedBy (X 0).1 C) (ht : t ∈ Icc 0 b) :
    PairBound (X t) (spatialSize D K C M) := by
  have hp := mul_nonneg (coefficient_pos D hK).le hM
  have h₁ := add_le_add_left ht.2 (1:ℝ)
  have hh : smoothSize g M (coefficient D K*M) ≤ spatialSize D K C M :=
    le_add_of_nonneg_left hc
  have ha : Icc t (t+1) ⊆ Icc 0 (b+1) := Icc_subset_Icc ht.1 h₁
  refine ⟨?_,(back_cap h.arc D.hg (ha.trans hi) hp (hm _ ⟨ht.1.trans
    (le_add_of_nonneg_right zero_le_one),h₁⟩) (fun r hr =>
      h.total_bound (hi (ha hr)) (hm r (ha hr)))).mono hh⟩
  rcases le_total 1 t with hl|hl
  · have hj : Icc (t-1) (t+1) ⊆ Icc 0 (b+1) := Icc_subset_Icc (sub_nonneg.mpr hl) h₁
    exact ((h.interior hK (hj.trans hi) hM (fun r hr => hm r (hj hr))).1).mono hh
  have hj : Icc 0 t ⊆ Icc 0 (b+1) :=
    Icc_subset_Icc_right (ht.2.trans (le_add_of_nonneg_right zero_le_one))
  have he := h.arc.forward D.hg (hj.trans hi) ht.1
  rw [sub_zero] at he
  have hb := he.short_spatial D.hg hl hc hx (M := coefficient D K*M) (by
    filter_upwards [dt_ae_closed 0 t] with r hr
    simp only [offset,zero_add,firstPart]
    exact (norm_fst_le _).trans (h.total_bound (hi (hj hr)) (hm _ (hj hr)))) hp
  simp only [offset,zero_add,firstPart] at hb
  refine hb.mono ?_
  unfold spatialSize smoothSize
  linarith only [mul_nonneg (nashFactor_pos g).le hM]

end Variation
end Datum
end HeatSelection.Switch
