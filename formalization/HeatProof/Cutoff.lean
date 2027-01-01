module

public import HeatProof.Ball
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Interior cutoffs and uniform control of the boundary error
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


open Real

def inside (g : Geometry) (k : ℕ) : Space g → ℝ :=
  Real.smoothTransition ∘ ((k:ℝ) • wall g - fun _ => (1:ℝ))

/-- Derivative of the cutoff with respect to the defining function. -/
def slope (g : Geometry) (k : ℕ) : Space g → ℝ :=
  fun x => k * deriv Real.smoothTransition (k * wall g x - 1)

theorem inside_apply (g : Geometry) (k : ℕ) (x : Space g) :
    inside g k x = Real.smoothTransition (k * wall g x - 1) := rfl

theorem inside_bounds (g : Geometry) (k : ℕ) (x : Space g) :
    inside g k x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem slope_nonneg (g : Geometry) (k : ℕ) (x : Space g) : 0 ≤ slope g k x :=
  mul_nonneg (Nat.cast_nonneg _) smoothTransition.monotone.deriv_nonneg

theorem slope_continuous (g : Geometry) (k : ℕ) : Continuous (slope g k) :=
  continuous_const.mul (((smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).comp
    ((continuous_const.mul (wall_smooth g).continuous).sub continuous_const))

theorem inside_test (hg : Allowed g) (k : ℕ) : Test (domain g) (inside g k) := by
  have hs : tsupport (inside g k) ⊆ {x | 1 ≤ k * wall g x} := by
    refine closure_minimal ?_ (isClosed_le continuous_const
      (continuous_const.mul (wall_smooth g).continuous))
    intro x hx
    exact le_of_not_ge fun h => hx (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h))
  have hi : tsupport (inside g k) ⊆ domain g := by
    intro x hx
    apply (wall_pos hg).mp
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hs hx)) (Nat.cast_nonneg _)
  refine ⟨smoothTransition.contDiff.comp
    (((wall_smooth g).const_smul (k:ℝ)).sub contDiff_const),?_,hi⟩
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (hi.trans Metric.ball_subset_closedBall)

theorem partial_inside (g : Geometry) (k : ℕ) (i : Fin g.n) (x : Space g) :
    partialAt i (inside g k) x = slope g k x * (-2 * coord i x) := by
  have hc : ContDiff ℝ ∞ ((k:ℝ) • wall g : Space g → ℝ) :=
    (wall_smooth g).const_smul (k:ℝ)
  rw [inside, partial_chain (φ := (k:ℝ) • wall g - fun _ => (1:ℝ)) (hc.sub contDiff_const)
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)),
    partial_sub hc contDiff_const,partial_const,partial_smul (wall_smooth g),partial_wall]
  simp only [slope,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  ring

theorem slope_zero_above {r : ℝ} (hr : 1 < r) : deriv Real.smoothTransition r = 0 := by
  have he : smoothTransition =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hr] with _ h using smoothTransition.one_of_one_le (le_of_lt h)
  exact he.deriv_eq.trans (deriv_const r _)

theorem inside_eventually (hg : Allowed g) {x : Space g} (hx : x ∈ domain g) :
    ∀ᶠ k : ℕ in atTop, inside g k x = 1 ∧ slope g k x = 0 := by
  have h := tendsto_natCast_atTop_atTop.atTop_mul_const ((wall_pos hg).mpr hx)
  filter_upwards [h.eventually (eventually_gt_atTop 2)] with k hk
  have he : 1 < k * wall g x - 1 := by linarith only [hk]
  exact ⟨smoothTransition.one_of_one_le he.le,by rw [slope,slope_zero_above he,mul_zero]⟩

theorem slope_wall_bound (hg : Allowed g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x : Space g), x ∈ domain g →
      |slope g k x * wall g x| ≤ C := by
  have hc := (smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.mul (continuous_id.add (continuous_const (y := (1:ℝ))))).continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun k x hx => ?_⟩
  by_cases h : 1 < k * wall g x - 1
  · rw [slope,slope_zero_above h,mul_zero,zero_mul,abs_zero]
    exact le_max_left _ _
  · have hn := mul_nonneg (Nat.cast_nonneg k) ((wall_pos hg).mpr hx).le
    have h' := hC (k * wall g x - 1) ⟨by linarith only [hn],le_of_not_gt h⟩
    simp only [Pi.mul_apply,Pi.add_apply,id_eq,sub_add_cancel,Real.norm_eq_abs] at h'
    rw [slope,mul_comm (k:ℝ),mul_assoc]
    exact h'.trans (le_max_right _ _)

end HeatSelection
