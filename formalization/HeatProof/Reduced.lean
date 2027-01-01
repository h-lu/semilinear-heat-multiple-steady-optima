module

public import HeatProof.Slope

/-!
# Closing a segment and bounding the value correction on Hilbert balls
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

def closingFactor (g : Geometry) : ℝ := (1 - Real.exp (-gap g))⁻¹

theorem closing_denom (hg : Allowed g) : 0 < 1 - Real.exp (-gap g) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (gap_pos hg)))

theorem closing_pos (hg : Allowed g) : 0 < closingFactor g := inv_pos.mpr (closing_denom hg)

theorem Heat.close (hy : Heat P T x u y) (hp : Model P) (hT : 1 ≤ T) :
    ∃ z, Loop P T u z ∧ dist x (z 0) ≤ closingFactor g * dist x (y T) := by
  obtain ⟨z,hz,_⟩ := hp.loop_exists (lt_of_lt_of_le one_pos hT) hy.2.1
  have hi := hy.contract hz.2.1 hp (right_mem_Icc.mpr hy.1) EventuallyEq.rfl
  rw [hz.2.2] at hi
  have he : Real.exp (-(gap g*T)) ≤ Real.exp (-gap g) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right (gap_pos hp.geometry).le hT))
  refine ⟨z,hz,?_⟩
  rw [closingFactor,le_inv_mul_iff₀ (closing_denom hp.geometry)]
  linarith only [dist_triangle x (y T) (z 0),hi,mul_le_mul_of_nonneg_right he
    (dist_nonneg (x := x) (y := z 0))]

theorem Model.lower_zero (hp : Model P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 0 ≤ T → -C ≤ reduced P T 0 := by
  obtain ⟨S,hs,hS⟩ := hp.optimal_bound 0
  let D := closingFactor g * S
  let A := replayFactor P * (S+‖target hp‖+D)
  have hd := mul_nonneg (closing_pos hp.geometry).le hs
  have hA : 0 ≤ A := mul_nonneg hp.factor_pos.le
    (add_nonneg (add_nonneg hs (norm_nonneg _)) hd)
  refine ⟨max (rho P) (A*D),hp.rho_nonneg.trans (le_max_left _ _),fun {T} ht => ?_⟩
  unfold reduced
  rcases le_total T 1 with h|h
  · linarith only [hp.value_nonneg ht 0,le_max_left (rho P) (A*D),
      mul_le_of_le_one_right hp.rho_nonneg h]
  obtain ⟨u,y,hy,he⟩ := hp.optimal_exists ht 0
  obtain ⟨z,hz,hc⟩ := hy.1.close hp h
  have hs' := hS norm_zero.le hy
  rw [dist_zero_left (y T)] at hc
  have hD : dist (0:H g) (z 0) ≤ D := hc.trans (mul_le_mul_of_nonneg_left
    (hs' _ (right_mem_Icc.mpr ht)) (closing_pos hp.geometry).le)
  have hr := hy.1.replay_upper hz.2.1 hp hs' hD
  have hu : cost P T u z ≤ value P T 0 + A*D := by
    rw [← he]
    exact hr.trans (add_le_add_right (mul_le_mul_of_nonneg_left hD hA) _)
  linarith only [hz.excess_nonneg hp,hu,le_max_right (rho P) (A*D)]

theorem Model.reduced_lipschitz (hp : Model P) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : ℝ} {x c : H g}, 0 ≤ T → ‖x‖ ≤ R → ‖c‖ ≤ R →
      |reduced P T x - reduced P T c| ≤ K * dist x c := by
  obtain ⟨K,hK,h⟩ := hp.value_lipschitz R hR
  exact ⟨K,hK,fun ht hx hc => by rw [reduced,reduced,sub_sub_sub_cancel_right]; exact h ht hx hc⟩

theorem Model.reduced_bound (hp : Model P) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {x : H g}, 0 ≤ T → ‖x‖ ≤ R → |reduced P T x| ≤ C := by
  obtain ⟨K,hK,h⟩ := hp.reduced_lipschitz (max R 0) (le_max_right _ _)
  obtain ⟨A,hA,ha⟩ := hp.upper_zero
  obtain ⟨B,hB,hb⟩ := hp.lower_zero
  refine ⟨K*max R 0 + max A B,by positivity,fun {T x} ht hx => ?_⟩
  have h₀ : |reduced P T 0| ≤ max A B := abs_le.mpr
    ⟨(neg_le_neg (le_max_right _ _)).trans (hb ht),(ha ht).trans (le_max_left _ _)⟩
  have hx' := hx.trans (le_max_left R 0)
  have hi := h ht hx' (show ‖(0:H g)‖ ≤ max R 0 by simp)
  rw [dist_zero_right] at hi
  exact (abs_sub_abs_le_abs_sub _ _).trans (hi.trans (mul_le_mul_of_nonneg_left hx' hK))
    |> fun h' => by linarith only [h',h₀]

def excess (P : Problem g) (T : ℝ) (u : Input g) (y : Path g) := cost P T u y - rho P*T

theorem Model.error_bound (hp : Model P) (R E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      ‖x‖ ≤ R → Heat P T x u y → excess P T u y ≤ E → cost P T u y - value P T x ≤ C := by
  obtain ⟨A,hA,ha⟩ := hp.reduced_bound R
  refine ⟨max 0 (E+A),le_max_left _ _,fun hx hy he => le_trans ?_ (le_max_right _ _)⟩
  have h := (abs_le.mp (ha hy.1 hx)).1
  unfold reduced at h
  unfold excess at he
  linarith only [h,he]

end HeatSelection
