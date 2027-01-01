module

public import HeatProof.NegativeTrial

/-!
# The nonlinear threshold lies strictly below the linear threshold
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable (D : Datum g)


def fourthCost := D.threshold*‖D.mulN‖*(size g)^4

theorem fourth_nonneg : 0 ≤ D.fourthCost :=
  mul_nonneg (mul_nonneg D.threshold_pos.le (norm_nonneg _)) (by positivity)

variable {d : ℝ} {y : H g}

theorem first_norm_scale (hd : 0 < d) : ‖(-d) • D.first‖ = d := by
  rw [norm_smul,D.first_norm,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos hd]

theorem trial_power (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hy : D.Static ε y ((-d) • D.first)) :
    d^2 + 2*ε*d^3*D.trialGain - D.fourthCost*d^4 ≤ D.threshold * D.readout y := by
  have hs := D.shape_small ((abs_of_pos he).le.trans he') hy
  rw [D.first_norm_scale hd] at hs
  have hm := (D.moment_bound _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) (norm_nonneg _))
  have h₁ : D.threshold * D.moment (Shape y) ≤ D.fourthCost*d^4 := by
    unfold fourthCost
    linarith only [mul_le_mul_of_nonneg_left hm D.threshold_pos.le]
  have h₂ : D.threshold * ⟪D.Y,D.mulN (greenMap D.hg (Shape y))⟫_ℝ = ⟪D.P,Shape y⟫_ℝ := by
    rw [P,back,green_self,real_inner_smul_left,D.mulN_ae.symm]
  have hy' : y = (-d) • D.Y + (-ε) • greenMap D.hg (Shape y) := by
    rw [neg_smul ε,← sub_eq_add_neg,Y,← map_smul (transfer D.hg)]
    exact D.static_eq.mp hy
  have h₃ : d^2 + 2*ε*d^3*D.trialGain ≤ D.threshold * D.moment y := by
    conv_rhs => rw [hy',D.polarized,D.moment_smul,D.moment_smul,map_smul,
      real_inner_smul_left,real_inner_smul_right]
    linarith only [congrArg (d^2 * ·) D.Y_unit,congrArg (2*ε*d * ·) h₂,
      mul_le_mul_of_nonneg_left (D.trial_lower he hd hd' hy) (show 0 ≤ 2*ε*d by positivity),
      mul_nonneg (mul_nonneg D.threshold_pos.le (sq_nonneg ε))
        (D.moment_nonneg (greenMap D.hg (Shape y)))]
  rw [D.readout_eq]
  linarith only [h₁,h₃]

theorem drop : ∃ c : ℝ, 0 < c ∧ ∀ ε β : ℝ, 0 < ε → ε ≤ 1 → 0 < β → β < c*ε^2 →
    ∃ y u, D.Static ε y u ∧ ‖u‖^2 + β*‖observe g y‖^2 < D.threshold*D.readout y := by
  let t := min 1 (D.trialGain/(1+D.fourthCost))
  have hf := D.fourth_nonneg
  have ht : 0 < t := lt_min one_pos (div_pos D.trialGain_pos (by positivity))
  have ht' : t*D.fourthCost ≤ D.trialGain := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + D.fourthCost)).mp
      (show t ≤ D.trialGain/(1+D.fourthCost) from min_le_right _ _)
    linarith only [h,ht]
  have hk := size_pos D.hg
  refine ⟨t*D.trialGain/(size g)^2,div_pos (mul_pos ht D.trialGain_pos) (by positivity),?_⟩
  intro ε β he he' hb hb'
  let d := t*ε
  have hd : 0 < d := mul_pos ht he
  have hd' : d ≤ 1 := (mul_le_of_le_one_right ht.le he').trans (min_le_left _ _)
  have ha : |ε| ≤ 1 := (abs_of_pos he).le.trans he'
  obtain ⟨y,hy,_⟩ := D.static_exists ha ((-d) • D.first)
  refine ⟨y,_,hy,?_⟩
  have hs := (observe_le y).trans (D.stat_norm ha hy)
  rw [D.first_norm_scale hd] at hs ⊢
  have h₁ := D.trial_power he he' hd hd' hy
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2) hb.le
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hb'
  have h₃ := mul_lt_mul_of_pos_right hb' (sq_pos_of_pos hd)
  have h₄ := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ ε*d^3)
  unfold d at *
  linarith only [h₁,h₂,h₃,h₄]

end Datum
end HeatSelection.Switch
