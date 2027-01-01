module

public import HeatProof.LoopReading

/-!
# A strict cost advantage uniform in all subsequently tuned parameters
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}
variable {κ : Kernels} {β : ℝ} {X Y : H (segment r R)}
    {Y₀ V₀ L₀ D₀ F₀ : ℝ → ℝ → ℝ}
variable {Y' : ℝ → ℝ → ℝ} {y' : Path (segment r R)} {u' : Input (segment r R)}

theorem scaled_cycle {P : Problem (segment r R)} (hp : Model P) (hl : Loop P T u' y') :
    (∫ t, scaled P (y' t) (u' t) ∂dt 0 T) = 2*r*(cost P T u' y'-T*running P 0 0) := by
  unfold scaled cost
  rw [integral_const_mul,integral_sub (hl.2.1.running_integrable hp) (integrable_const _),
    integral_const,dt_univ hl.1.le,sub_zero,smul_eq_mul]

theorem PeriodicExample.gain (he : PeriodicExample R r ε U Y' y' u')
    (κ : Kernels) (hβ : 0 < β) (hT : 1 ≤ T) :
    ∃ M : ℝ, 0 < M ∧ ∀ ⦃η θ : ℝ⦄, Regime R r M η → θ ∈ Icc 0 T →
      cost (κ.problem R r β θ M η) (cycle ε) u' y' / cycle ε <
        running (κ.problem R r β θ M η) 0 0 := by
  obtain ⟨C,hC,h⟩ := he.reward κ hT
  let W (t : ℝ) := amount (u' t)^2/2 + r*β*‖observe (segment r R) (y' t)‖^2+C
  let L := cycle ε
  have hw : Integrable W (dt 0 L) := by
    have hu := he.input
    have hy := he.state
    have hc : Continuous W :=
      ((((continuous_const.mul hu.norm).pow 2).div_const 2).add
        (continuous_const.mul (((observe (segment r R)).continuous.comp hy).norm.pow 2))).add
          continuous_const
    exact hc.integrableOn_Icc
  have h₁ : Integrable (U 11) (dt 0 L) := (he.jets.bound 11).smooth.continuous.integrableOn_Icc
  have h₂ := he.jets.positive he.scale.pos
  obtain ⟨M,hM⟩ := exists_gt (max 0 ((∫ t, W t ∂dt 0 L)/(103950*(∫ t, U 11 t ∂dt 0 L))))
  have hm := (div_lt_iff₀ h₂).mp ((le_max_right _ _).trans_lt hM)
  refine ⟨M,(le_max_left _ _).trans_lt hM,?_⟩
  intro η θ hr hθ
  let P := κ.problem R r β θ M η
  have hp := κ.model hr.geom hβ θ M η
  have hl := he.loop P rfl
  have hi : Integrable (fun t => scaled P (y' t) (u' t)) (dt 0 L) :=
    ((hl.2.1.running_integrable hp).sub (integrable_const _)).const_mul _
  have hh : (∫ t, scaled P (y' t) (u' t) ∂dt 0 L) ≤
      ∫ t, W t-M*(103950*U 11 t) ∂dt 0 L := by
    refine integral_mono hi (hw.sub ((h₁.const_mul 103950).const_mul M)) (fun t => ?_)
    unfold P W
    rw [Kernels.scaled_eq hp hr.layer hr.inside (he.joint.spatial t) (he.value t)]
    linarith only [h hr hθ t]
  rw [scaled_cycle hp hl,integral_sub hw ((h₁.const_mul 103950).const_mul M),
    integral_const_mul,integral_const_mul] at hh
  have hn := hh.trans_lt (sub_neg.mpr hm)
  rw [div_lt_iff₀ hl.1,mul_comm (running _ 0 0)]
  exact sub_neg.mp (neg_of_mul_neg_right hn (mul_nonneg zero_le_two hr.radius.le))

end HeatSelection.Cubic
