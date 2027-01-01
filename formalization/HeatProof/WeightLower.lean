module

public import HeatProof.WeightMoment

/-!
# A nonzero path has uniformly positive successive weighted mass ratios
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman
variable {α τ s T c M L : ℝ} {y v h : Path g} {hg : Allowed g}
variable {χ : ℝ → ℝ}

theorem massN_step (hχ : Continuous χ) (hy : ContinuousOn y (Icc s T))
    (hc : 0 ≤ c) (hh : c*massN α χ y s T 0 ≤ massN α χ y s T 1) (n : ℕ) :
    c*massN α χ y s T n ≤ massN α χ y s T (n+1) := by
  have hi := power_int α hχ hy
  have h := integral_mono ((((hi 1).sub ((hi 0).const_mul c))).const_mul (c^n))
    ((hi (n+1)).sub ((hi n).const_mul c)) (fun t => power_ineq _ _ _ _ _ hc)
  rw [integral_const_mul,integral_sub' (hi 1) ((hi 0).const_mul c),
    integral_sub' (hi (n+1)) ((hi n).const_mul c),integral_const_mul,integral_const_mul] at h
  exact sub_nonneg.mp ((mul_nonneg (pow_nonneg hc _) (sub_nonneg.mpr hh)).trans h)

theorem massN_lower (hχ : Continuous χ) (hy : ContinuousOn y (Icc s T))
    (hh : 0 < massN α χ y s T 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, d*massN α χ y s T n ≤ massN α χ y s T (n+1) ∧
      0 < massN α χ y s T (n+1) := by
  let A := massN α χ y s T 0
  have ha : 0 ≤ A := massN_nonneg _ _ _ _ _ _
  let d := massN α χ y s T 1/(A+1)
  have hd : 0 < d := div_pos hh (by positivity)
  have h₀ : d*A ≤ massN α χ y s T 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans
      ((le_div_iff₀ (show 0 < A+1 by positivity)).mp le_rfl)
  have he := massN_step hχ hy hd.le h₀
  refine ⟨d,hd,fun n => ⟨he n,?_⟩⟩
  induction n with
  | zero => exact hh
  | succ n ih => exact lt_of_lt_of_le (mul_pos hd ih) (he _)

theorem W_injective (α τ : ℝ) : Function.Injective (W g α τ) := by
  intro x y h
  apply Lp.ext
  filter_upwards [W_ae g α τ x,W_ae g α τ y] with ξ h₁ h₂
  rw [h] at h₁
  exact mul_left_cancel₀ (show weight α τ ξ ≠ 0 from (Real.exp_pos _).ne')
    (h₁.symm.trans h₂)

theorem massN_zero (hχ : Continuous χ) (hc : ∀ t ∈ Ioo s T, χ t ≠ 0)
    (hy : ContinuousOn y (Icc s T)) (ht : s < T)
    (hz : massN α χ y s T 1 ≤ 0) : EqOn y 0 (Icc s T) := by
  have hi := power_int α hχ hy 1
  have h₀ := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hi).mp
    (hz.antisymm (massN_nonneg _ _ _ _ _ _))
  refine Measure.eqOn_Icc_of_ae_eq volume ht.ne ?_ hy continuousOn_const
  filter_upwards [h₀,dt_ae s T] with t h h'
  have hh := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  rw [power,pow_one,Nat.cast_one,smul_eq_zero] at hh
  exact W_injective α 1 ((hh.resolve_left (hc _ h')).trans (map_zero (W g α 1)).symm)

end Carleman
end HeatSelection
