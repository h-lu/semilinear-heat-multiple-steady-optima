module

public import HeatProof.Jacobi

/-!
# The limiting equal-cost and stationary conditions determine the center slope
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem Arc.slope_pos (he : Arc R u v) (hR : 0 ≤ R) (hb : 0 < v 0) :
    0 < v R :=
  hb.trans_le ((he.order hb.le hR).2 (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR)

theorem Arc.center_pos (he : Arc R u v) (hR : 0 < R) (hb : 0 < v 0) :
    0 < u R :=
  (mul_pos hb hR).trans_le (he.lower hb.le (right_mem_Icc.mpr hR.le))

theorem Arc.slope_of_flux (he : Arc R u v) (hR : 0 ≤ R) (hd : 0 < v R) :
    0 < v 0 := by
  by_contra! hn
  have h := (he.neg.order (neg_nonneg.mpr hn) hR).2
    (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR
  exact hd.not_ge (le_trans (neg_le_neg_iff.mp h) hn)

theorem Arc.jac_relation (he : Arc R u v) (hR : 0 < R) (hb : 0 < v 0)
    (he' : Equation 0 R w h (fun t => 3*u t^2*w t)) (hw : w 0 = 0) :
    h R = h 0 * jacSlope u v R := by
  have hj := he.jacobi hR.le
  have hk := he'.sub (hj.scale (h 0))
  have hs := hk.zero (by simp [hw,he.jac_zero]) (by simp [jacSlope_zero u hb])
    ((continuousOn_const (c := (3:ℝ))).mul ((he.cont hR.le).pow 2))
    (Eventually.of_forall fun t => by
      simp only [Pi.mul_apply,Pi.pow_apply]
      exact ⟨by positivity,by ring⟩)
  exact sub_eq_zero.mp (hs _ (right_mem_Icc.mpr hR.le)).2

structure Matched (R θ : ℝ) (u v : ℝ → ℝ) : Prop extends Arc R u v where
  initial : 0 < v 0
  center : v R = R*u R^3
  tie : θ*v 0^3 = 2*v R^2

theorem Arc.matched (he : Arc R u v) (hR : 0 < R) (hθ : 0 ≤ θ) (hc : 0 < c)
    (ht : c/2 = θ*v 0^3)
    (h₁ : 2*jacSlope u v R*c = 2*v R*(3*θ*v 0^2))
    (h₂ : 2*jacSlope u v R*(2*v R) = 3*θ*v 0^2) :
    Matched R θ u v := by
  have hp : 0 < θ*v 0^3 := ht ▸ half_pos hc
  have hb : 0 < v 0 := by
    by_contra! hn
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos hθ
      (by simpa only [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (v 0)) hn))
  have hd := he.slope_pos hR.le hb
  have ha := he.center_pos hR hb
  have hj : 0 < jacSlope u v R := by unfold jacSlope;positivity
  have heq : c = (2*v R)^2 := by
    apply mul_left_cancel₀ (show 2*jacSlope u v R ≠ 0 by positivity)
    rw [h₁,← h₂]
    ring
  refine ⟨he,hb,?_,by linarith only [heq,ht]⟩
  have h₃ : 2*v 0*jacSlope u v R = 2*v R+R*u R^3 := by
    rw [jacSlope,mul_inv_cancel_left₀ (by positivity)]
  apply mul_left_cancel₀ (show v R ≠ 0 by positivity)
  linarith only [congrArg (fun x => x*v 0) h₂,congrArg (fun x => x*v R) h₃,heq,ht]

end HeatSelection.Cubic
