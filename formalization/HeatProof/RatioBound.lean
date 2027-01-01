module

public import HeatProof.WellPotentials

/-!
# Control of quotient errors on the whole open ball
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well} {X Z : H g}

namespace Fits
variable (h : b.Fits w)


variable {δ : ℝ}

include h in
theorem ratio_le (ha : WallBound (w.A+D.Y) δ) (hr : WallBound (w.R+D.P) δ) :
    ∀ᵐ ξ ∂dx g, |q w ξ-D.P ξ/D.Y ξ| ≤ δ*(1+b.top)/b.c := by
  filter_upwards [ha,hr,Lp.coeFn_add w.A D.Y,Lp.coeFn_add w.R D.P,Lp.coeFn_neg w.A,
    (fits_pair h).floor,(fits_pair h).positive,b.refPair.quotient,D.Y_pos,dx_ae g]
    with ξ ha hr hA hR hn hx hp hc hY hξ
  rw [hn,Pi.neg_apply] at hp hx
  rw [hA,Pi.add_apply] at ha
  rw [hR,Pi.add_apply] at hr
  have hn' := neg_pos.mp hp
  have e : (q w ξ-D.P ξ/D.Y ξ)*w.A ξ =
      (w.R ξ+D.P ξ)-D.P ξ/D.Y ξ*(w.A ξ+D.Y ξ) := by
    rw [q,sub_mul,div_mul_cancel₀ _ hn'.ne,mul_add,div_mul_cancel₀ _ hY.ne']
    ring
  have ht : |q w ξ-D.P ξ/D.Y ξ| * (b.c * wall g ξ) ≤
      δ*(1+b.top) * wall g ξ := by
    apply (mul_le_mul_of_nonneg_left (hx.trans (neg_le_abs _)) (abs_nonneg _)).trans
    rw [← abs_mul,e]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply (add_le_add hr (mul_le_mul hc.2 ha (abs_nonneg _) b.top_pos.le)).trans_eq
    ring
  rw [le_div_iff₀ b.pos]
  exact (mul_le_mul_iff_left₀ ((wall_pos D.hg).mpr hξ)).mp (by rwa [mul_assoc])

theorem operator (ha : WallBound (w.A+D.Y) δ) (hr : WallBound (w.R+D.P) δ)
    (x : H g) :
    ‖h.Q x-b.refPair.Q x‖ ≤ (δ*(1+b.top)/b.c)*‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.ratio_le ha hr,h.ratio x,b.refPair.action x,
    Lp.coeFn_sub (h.Q x) (b.refPair.Q x)] with ξ hh he hf hs
  rw [hs,Pi.sub_apply,he,hf,← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem W_error (ha : WallBound (w.A+D.Y) δ) (hr : WallBound (w.R+D.P) δ)
    (x : H g) :
    ‖h.W x-b.potential x‖ ≤ (δ*(1+b.top)/b.c+w.ε)*‖x‖ := by
  rw [W,potential,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,sub_right_comm,← map_sub,add_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul_of_nonneg w.ep.le]
  exact add_le_add ((inside_le _ _).trans (h.operator ha hr x))
    (mul_le_mul_of_nonneg_left (K.norm _ _) w.ep.le)

end Fits
end Datum.Bounds
end HeatSelection.Switch
