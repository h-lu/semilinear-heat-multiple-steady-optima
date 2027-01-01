module

public import HeatProof.TimeSupport

/-!
# Simultaneous time derivative estimates for the state and free-terminal adjoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {hp : Model P} {T s t r L M S R C A B : ℝ} {x c d : H g}
    {u : Input g} {y p v q l : Path g}


theorem Model.velocity_budget (hp : Model P) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y : Path g⦄, 1 ≤ T → ‖x‖ ≤ R →
      Optimal P T x u y → ∃ v, StrongEquation P 1 T y (force hp.geometry u) v ∧
        (∫ r, ‖v r‖^2 ∂dt 1 T) ≤ M*T := by
  obtain ⟨C,hC,hc⟩ := hp.action_rate R
  have hg := strength_pos hp.geometry
  refine ⟨2*(R^2+2*C/strength g+C)+2*C,by positivity,?_⟩
  intro T x u y ht hx ho
  have ha : cost P T u y ≤ C*T := by
    simpa only [sub_zero,action,cost] using hc hx ho le_rfl ho.1.1 le_rfl
  obtain ⟨v,hv,he⟩ := ho.1.positive_velocity hp one_pos ht (ho.1.work_le hp ha)
  refine ⟨v,hv,he.trans ?_⟩
  unfold smoothBound
  rw [div_one,← mul_assoc 2 C T,mul_div_right_comm (2*C) T (strength g)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2,le_mul_of_one_le_right (sq_nonneg R) ht]

structure SpeedBudget (hp : Model P) (T : ℝ) (x : H g) (u : Input g) (y p : Path g)
    (R M : ℝ) : Prop extends System hp T x u y p R where
  optimal : Optimal P T x u y
  size : 0 ≤ R
  budget : ∃ v q l, StrongEquation P 1 T y (force hp.geometry u) v ∧ Backward hp T y p q l ∧
    (∫ r, ‖v r‖^2 ∂dt 1 T)+(∫ r, ‖q r‖^2 ∂dt 0 T) ≤ M*T

theorem Model.speed_budget (hp : Model P) (hR : 0 ≤ R) :
    ∃ S M, 0 ≤ M ∧ ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y : Path g⦄, 1 ≤ T →
      BoundedBy x R → Optimal P T x u y → ∃ p, SpeedBudget hp T x u y p S M := by
  obtain ⟨C,hC,hc⟩ := hp.velocity_budget (R*‖ones g‖)
  obtain ⟨N,hN,hn⟩ := hp.optimal_input_bound (R*‖ones g‖)
  let S := stateCap g R (R*‖ones g‖) N
  obtain ⟨A,B,hA,hB,hb⟩ := hp.backward S
  refine ⟨max S A,C+B,add_nonneg hC hB,?_⟩
  intro T x u y ht hx ho
  have hy := ho.1.bounded hp hx.norm_le hx hR (hn hx.norm_le ho) hN
  obtain ⟨p,q,l,hp',ha,hq⟩ := hb ho.1.1 ho.1.2.2.1 hy
  obtain ⟨v,hv,he⟩ := hc ht hx.norm_le ho
  refine ⟨p,⟨ho.1,hp'.adjoint ho.1.1,ho.stationary hp' hx hR ha hA,
    fun _ hr => (hy _ hr).mono (le_max_left _ _),
    fun _ hr => (ha _ hr).mono (le_max_right _ _)⟩,ho,hA.trans (le_max_right _ _),
    v,q,l,hv,hp',?_⟩
  rw [add_mul]
  exact add_le_add he hq

end HeatSelection
