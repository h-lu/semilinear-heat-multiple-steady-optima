module

public import HeatProof.MatchedArc

/-!
# Uniqueness of the positive equal-cost profile in the point-source limit
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}

theorem Arc.scale_lower (he : Arc R u v) (he' : Arc R w h)
    (hR : 0 < R) (hb : 0 < v 0) (hk : 1 ≤ k) (hc : k*v 0 ≤ h 0) :
    ∀ t ∈ Icc 0 R, k*u t ≤ w t := by
  have hi := he'.toEquation.sub (he.scale k)
  have hu := he.cont hR.le
  have hw := he'.cont hR.le
  have hq : ContinuousOn (fun t => w t^2+w t*(k*u t)+(k*u t)^2) (Icc 0 R) := by fun_prop
  intro t ht
  apply sub_nonneg.mp
  refine (hi.compare (by simp [he.wall,he'.wall]) (sub_nonneg.mpr hc) hq ?_ t ht).1
  filter_upwards [dt_ae_closed 0 R] with x hx
  refine ⟨secant_pos _ _,?_⟩
  have hp := (mul_nonneg hb.le hx.1).trans (he.lower hb.le hx)
  have hk' := one_le_pow₀ hk (n := 2)
  have hh : 0 ≤ k := zero_le_one.trans hk
  have hh' := mul_le_mul_of_nonneg_right hk' (mul_nonneg hh (pow_nonneg hp 3))
  linarith only [hh']

theorem Matched.not_lt {θ' : ℝ} (he : Matched R θ u v) (he' : Matched R θ' w h)
    (hR : 0 < R) (hlt : v 0 < h 0) : False := by
  have hb := he.initial
  have hc := he'.initial
  have ha := he.center_pos hR hb
  have hd := he'.center_pos hR hc
  have h₁ := he.scale_lower he'.toArc hR hb ((one_lt_div hb).mpr hlt).le
    (div_mul_cancel₀ (h 0) hb.ne').le R (right_mem_Icc.mpr hR.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at h₁
  have h₂ : u R < w R := by
    apply lt_of_mul_lt_mul_right _ hb.le
    rw [mul_comm (u R)]
    exact (mul_lt_mul_of_pos_right hlt ha).trans_le h₁
  have h₃ : h 0*u R^2 < v 0*w R^2 := by
    calc
      _ = h 0*u R*u R := by ring
      _ ≤ w R*v 0*u R := mul_le_mul_of_nonneg_right h₁ ha.le
      _ < w R*v 0*w R := mul_lt_mul_of_pos_left h₂ (by positivity)
      _ = _ := by ring
  have h₄ := pow_lt_pow_left₀ h₃ (by positivity) (by decide : (2:ℕ) ≠ 0)
  have hu := he.energy (right_mem_Icc.mpr hR.le)
  have hw := he'.energy (right_mem_Icc.mpr hR.le)
  rw [he.center] at hu
  rw [he'.center] at hw
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h₂.le 2)
    (show 0 ≤ R^2*u R^4*w R^4 by positivity)
  linarith only [h₄,h₅,congrArg (fun t => t*w R^4) hu,congrArg (fun t => t*u R^4) hw]

theorem Matched.unique {θ' : ℝ} (he : Matched R θ u v) (he' : Matched R θ' w h)
    (hR : 0 < R) : v 0 = h 0 ∧ EqOn u w (Icc 0 R) := by
  have hb : v 0 = h 0 := le_antisymm (le_of_not_gt (he'.not_lt he hR)) (le_of_not_gt (he.not_lt he' hR))
  refine ⟨hb,fun t ht => le_antisymm ?_ ?_⟩
  · simpa only [one_mul] using he.scale_lower he'.toArc hR he.initial le_rfl
      (by rw [one_mul,hb]) t ht
  simpa only [one_mul] using he'.scale_lower he.toArc hR he'.initial le_rfl
    (by rw [one_mul,hb]) t ht

theorem Reflected.determine (hu : Reflected R u) (hw : Reflected R w)
    (he : EqOn (plus R u) (plus R w) (Icc 0 R)) : EqOn u w (Icc (-R) R) := by
  intro t ht
  rcases le_total 0 t with h|h
  · have h' := he (show R-t ∈ Icc 0 R from ⟨sub_nonneg.mpr ht.2,sub_le_self _ h⟩)
    simpa only [plus,sub_sub_cancel] using h'
  have hi : t+R ∈ Icc 0 R := ⟨by linarith only [ht.1],by linarith⟩
  have h' := (hu hi).trans ((he hi).trans (hw hi).symm)
  simpa only [face,Side.atX,add_sub_cancel_right] using h'

end HeatSelection.Cubic
