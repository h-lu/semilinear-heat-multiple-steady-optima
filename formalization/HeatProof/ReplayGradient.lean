module

public import HeatProof.ThresholdTests

/-!
# A uniform quadratic upper estimate from replaying the same distributed control
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}


theorem Heat.replay_gap (hy : Heat P T x u y) (hz : Heat P T c u z) (hp : Model P) :
    (∫ r, ‖z r-y r‖^2 ∂dt 0 T) ≤ ‖c-x‖^2 / gap g := by
  have he := hz.dissipation hy hp (right_mem_Icc.mpr hy.1)
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    integral_zero,zero_div,add_zero] at he
  rw [le_div_iff₀ (gap_pos hp.geometry),mul_comm]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

theorem Backward.replay (hb : Backward hp T y p q l)
    (hy : Heat P T x u y) (hz : Heat P T c u z)
    (ht : TaylorBound P R L) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (hA : ∀ r ∈ Icc 0 T, BoundedBy (p r) A)
    (hc : ∀ r ∈ Icc 0 T, BoundedBy (y r) R) (hx : ∀ r ∈ Icc 0 T, BoundedBy (z r) R) :
    value P T c - cost P T u y ≤
      ⟪p 0,c-x⟫_ℝ + ((P.β/2+A*L)/gap g) * ‖c-x‖^2 := by
  have he := hb.increment hy hz ht hA hc hx
  simp only [sub_self,inner_zero_right,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,integral_zero,zero_div,add_zero] at he
  refine (sub_le_sub (hz.value_le hp) le_rfl).trans (he.trans (add_le_add le_rfl ?_))
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hy.replay_gap hz hp)
    (add_nonneg (half_pos hp.beta_pos).le (mul_nonneg ha hl))

end HeatSelection
