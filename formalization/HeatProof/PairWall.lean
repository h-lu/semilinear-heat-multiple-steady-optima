module

public import HeatProof.CostateWall

/-!
# Two-sided weighted estimates for both normalized fields
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable {D : Datum g} {w : ℕ → D.Well} {σ : ℕ → ℕ} {d : ℝ} {u : U g}


theorem AxisLimit.costate_wall (h : AxisLimit w u) : WallLimit (fun n => (w n).R + D.P) := by
  intro δ hδ
  have he : Tendsto (fun n => (w n).ε) atTop (𝓝 0) := h.small
  have h₁ := he.mul_const (1 + D.ceiling)
  rw [zero_mul] at h₁
  filter_upwards [h.r.eventual one_pos,h.free_uniform.eventual (half_pos hδ),
    h₁.eventually_le_const (half_pos hδ)] with n hr hf hn
  rw [sub_neg_eq_add] at hr hf
  have ha : BoundedBy ((w n).loadUnit + D.threshold • D.mulN D.Y) δ := by
    let v := multSlope (w n).a (w n).R
    rw [(w n).unit_equation,sub_add_eq_add_sub]
    filter_upwards [hr,hf,D.P_sup,Lp.coeFn_add (w n).R D.P,
      Lp.coeFn_sub ((w n).freeLoad + D.threshold • D.mulN D.Y) ((w n).ε • v),
      Lp.coeFn_smul (w n).ε v,multSlope_ae (w n).a (w n).R] with ξ hx hy hp hh hs he hv
    rw [hh,Pi.add_apply] at hx
    change |(_ - (w n).ε • v : H g) ξ| ≤ _
    rw [hs,Pi.sub_apply,he,Pi.smul_apply,smul_eq_mul]
    have hb : |v ξ| ≤ 1+D.ceiling := by
      rw [show v ξ = _ from hv,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (slope_bound _)).trans
      simpa only [add_sub_cancel_right] using
        (abs_sub ((w n).R ξ+D.P ξ) (D.P ξ)).trans (add_le_add hx hp)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (w n).ep]
    linarith only [hy,hn,mul_le_mul_of_nonneg_left hb (w n).ep.le]
  rw [(w n).R_eq,P,back,← map_add]
  exact green_wall D.hg hδ.le ha

/-- Both components are controlled without any normalization of the radius of the domain. -/
def Between (x : H g) (c C : ℝ) :=
  ∀ᵐ ξ ∂dx g, c * wall g ξ ≤ x ξ ∧ x ξ ≤ C * wall g ξ

theorem near_wall {X : ℕ → H g} {x : H g} {c C : ℝ}
    (hc : 0 < c) (hx : Between x c C)
    (h : WallLimit (fun n => X n + x)) :
    ∀ᶠ n in atTop, Between (-(X n)) (c/2) (C+c/2) := by
  filter_upwards [h _ (half_pos hc)] with n hn
  filter_upwards [hx,hn,Lp.coeFn_add (X n) x,Lp.coeFn_neg (X n)] with ξ hx he ha hb
  rw [ha,Pi.add_apply,abs_le] at he
  rw [hb,Pi.neg_apply]
  constructor <;> linarith only [he.1,he.2,hx.1,hx.2]

end Datum
end HeatSelection.Switch
