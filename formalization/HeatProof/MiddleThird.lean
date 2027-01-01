module

public import HeatProof.VelocityBudget

/-!
# An interior time with controlled derivatives for both components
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


theorem middle_third (ht : 3 ≤ T) :
    1 ≤ T/3 ∧ 0 < T/3 ∧ T/3 < 2*T/3 ∧ 2*T/3 < T := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem bounded_middle (ht : 3 ≤ T) (hv : MemLp v 2 (dt 1 T)) (hq : MemLp q 2 (dt 0 T))
    (hb : (∫ r, ‖v r‖^2 ∂dt 1 T)+(∫ r, ‖q r‖^2 ∂dt 0 T) ≤ M*T)
    {G : ℝ → Prop} (he : ∀ᵐ r ∂dt (T/3) (2*T/3), G r) :
    ∃ s ∈ Icc (T/3) (2*T/3), G s ∧
      ‖v s‖ ≤ Real.sqrt (3*M+1) ∧ ‖q s‖ ≤ Real.sqrt (3*M+1) := by
  obtain ⟨ha,hs,hi,hl⟩ := middle_third ht
  have hj := dt_mono ha hl.le
  have hk := dt_mono hs.le hl.le
  have hx := norm_sq_integrable hv
  have hy := norm_sq_integrable hq
  have hm := add_le_add (integral_mono_measure hj
    (Eventually.of_forall fun r => sq_nonneg ‖v r‖) hx)
    (integral_mono_measure hk (Eventually.of_forall fun r => sq_nonneg ‖q r‖) hy)
  have hu := hm.trans hb
  rw [← integral_add (hx.mono_measure hj) (hy.mono_measure hk)] at hu
  have : ∃ s ∈ Icc (T/3) (2*T/3), G s ∧ ‖v s‖^2+‖q s‖^2 ≤ 3*M+1 := by
    by_contra! hn
    have hw := (integral_mono_ae (integrable_const (3*M+1))
      ((hx.mono_measure hj).add (hy.mono_measure hk)) (by
        filter_upwards [dt_ae_closed (T/3) (2*T/3),he] with s hh hh'
        exact (hn s hh hh').le)).trans hu
    rw [integral_const,dt_univ hi.le,smul_eq_mul] at hw
    linarith only [hw,ht]
  obtain ⟨s,h₁,h₂,h₃⟩ := this
  exact ⟨s,h₁,h₂,Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans h₃),
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h₃)⟩

end HeatSelection
