module

public import HeatProof.Pulses

/-!
# Strict residual at small amplitude and comparison with the full nonlinear response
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


theorem min_slope (x y : ℝ) : min (x-y) 0 ≤ slope x-slope y := by
  rcases le_total y x with h|h
  · exact (min_le_right _ _).trans (sub_nonneg.mpr (slope_mono h))
  have he := slope_dist x y
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at he
  linarith only [(abs_le.mp he).1,min_le_left (x-y) (0:ℝ)]

theorem feedback_sub (D : Datum g) (x y : H g) {u : H g} (h : u ≤ D.feedback y) :
    D.lower_source (x-y) (D.feedback x-u) := by
  filter_upwards [D.feedback_ae x,D.feedback_ae y,Lp.coeFn_sub x y,Lp.coeFn_sub (D.feedback x) u,
    (Lp.coeFn_le _ _).mpr h] with ξ ha hb hc hd he
  rw [hc,hd,Pi.sub_apply,Pi.sub_apply]
  apply le_trans _ (sub_le_sub_left he _)
  rw [ha,hb,← mul_sub]
  exact mul_le_mul_of_nonneg_left (min_slope _ _) (mul_nonneg D.threshold_pos.le (D.pos _))

namespace SlowTest
variable (m : D.SlowTest k)

theorem x_wall : ByWall m.x := m.first.by_wall D.hg m.b.pos (one_pos.trans_le m.b.large)
theorem p_wall : ByWall m.p := m.last.by_wall D.hg m.b.pos (one_pos.trans_le m.b.large)
theorem x_floor : AboveWall m.x := m.first.above m.b.pos
theorem p_floor : AboveWall m.p := m.last.above m.b.pos
theorem x_nonneg : 0 ≤ m.x := m.x_floor.nonneg D.hg
theorem p_nonneg : 0 ≤ m.p := m.p_floor.nonneg D.hg

theorem amplitude :
    ∃ d : ℝ, 0 < d ∧ ∀ c ∈ Icc 0 d, c • m.j ≤ D.feedback (c • m.x) := by
  obtain ⟨M,hM,hm⟩ := cap_of_bound (m.state.bounded D.hg)
  obtain ⟨N,hN,hn⟩ := D.weight_bound
  have hd := D.threshold_pos
  let C := D.threshold*N*M^2
  have hC : 0 < C := by unfold C;positivity
  refine ⟨_,div_pos m.pos hC,?_⟩
  intro c hc
  have hl := (le_div_iff₀ hC).mp hc.2
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [D.feedback_ae (c • m.x),m.load,Lp.coeFn_smul c m.j,
    Lp.coeFn_smul c m.x,hm,hn] with ξ hf hj h₁ h₂ hx hn
  rw [hf,h₁,Pi.smul_apply,smul_eq_mul,h₂,Pi.smul_apply,smul_eq_mul]
  have he : c*m.x ξ - slope (c*m.x ξ) ≤ c^2*M^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    have ht := shape_sq (c*m.x ξ)
    rw [mul_pow] at ht
    linarith only [(abs_le.mp (slope_defect (c*m.x ξ))).1,ht,sq_nonneg (shape (c*m.x ξ)),
      shape_nonneg (c*m.x ξ),mul_le_mul_of_nonneg_left hh (sq_nonneg c)]
  have h₃ := mul_le_mul_of_nonneg_left he (mul_nonneg hd.le (D.pos ξ))
  have h₄ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hn)
    (show 0 ≤ D.threshold*c^2*M^2 by positivity)
  unfold C at hl
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hl hc.1,mul_le_mul_of_nonneg_left hj hc.1]

theorem supports (hd : 0 < d) (hs : ∀ r ∈ S, pulse k d a r • m.j ≤
    D.feedback (run k d a m.x r))
    (h : Forward S Y (inside D.hg ∘ R)) (e : Reverse S R (D.feedback ∘ Y)) :
    D.Cooperative S (Y-run k d a m.x) (R-run k d a m.p)
      (inside D.hg ∘ R-run k d a m.f) (D.feedback ∘ Y-run k d a m.j) := by
  refine ⟨h.sub (profile_forward m.state d a),e.sub (profile_reverse m.price d a),
    fun r _ => ?_,fun r hr => feedback_sub D _ _ (hs r hr)⟩
  rw [Pi.sub_apply,map_sub,Pi.sub_apply,Function.comp_apply,run,run,map_smul]
  exact sub_le_sub_left (ordered_smul (pulse_pos _ _ _ hd).le m.input) _

end SlowTest

end Datum
end HeatSelection.Switch
