module

public import HeatProof.StaticBounds

/-!
# A strictly improving negative trial at the threshold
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


theorem shape_lower {s t d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < t)
    (hs : s ≤ -d*t) : d^2 * shape t ≤ shape s := by
  have h : d^2 ≤ 1 := pow_le_one₀ hd.le hd'
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg (shape t))
  have h₂ : (d*t)^2 ≤ s^2 := by
    rw [← neg_sq s]
    exact pow_le_pow_left₀ (mul_pos hd ht).le (by linarith only [hs]) _
  have h₃ : 2*(d^2*shape t) + (d^2*shape t)^2 ≤ 2*shape s + shape s^2 := by
    rw [shape_sq s]
    apply le_trans _ h₂
    rw [mul_pow _ t,← shape_sq t]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg d)]
  nlinarith only [h₃,shape_nonneg s,mul_nonneg (sq_nonneg d) (shape_nonneg t)]

def trialGain := ⟪D.P,Shape D.Y⟫_ℝ

theorem trialGain_pos : 0 < D.trialGain := by
  have hp : ∀ᵐ ξ ∂dx g, 0 < ⟪D.P ξ,Shape D.Y ξ⟫_ℝ := by
    filter_upwards [D.P_pos,D.Y_pos,Shape_ae D.Y] with ξ h₁ h₂ he
    rw [he,Real.inner_apply]
    exact mul_pos h₁ (shape_pos h₂.ne')
  rw [trialGain,L2.inner_def]
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hp.mono fun _ h => h.le)) fun hz => ?_
  have h₁ := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ h => h.le)
    (L2.integrable_inner D.P (Shape D.Y))).mp hz.symm
  have : NeZero (dx g) := ⟨fun h => by simpa [h] using dx_pos D.hg⟩
  obtain ⟨_,h,e⟩ := (hp.and h₁).exists
  exact h.ne' e

variable {d : ℝ} {y : H g}

theorem trial_order (he : 0 < ε) (hy : D.Static ε y ((-d) • D.first)) :
    ∀ᵐ ξ ∂dx g, y ξ ≤ -d*D.Y ξ := by
  let z := greenMap D.hg (Shape y)
  have hp : Positive z := elliptic_nonneg D.hg (green_graph D.hg _) one_pos (by
    filter_upwards [Lp.coeFn_sub z (Shape y),Shape_ae y] with ξ hs hh
    intro _
    rw [hs,Pi.sub_apply,hh,one_mul]
    exact sub_le_self _ (shape_nonneg _))
  have h := D.static_eq.mp hy
  rw [map_smul] at h
  have heq : y = (-d) • D.Y - ε • z := h
  filter_upwards [Lp.coeFn_sub ((-d) • D.Y) (ε • z),Lp.coeFn_smul (-d) D.Y,
    Lp.coeFn_smul ε z,hp] with ξ ha hb hc hd
  rw [heq,ha,Pi.sub_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact sub_le_self _ (mul_nonneg he.le hd)

theorem trial_lower (he : 0 < ε) (hd : 0 < d) (hd' : d ≤ 1)
    (hy : D.Static ε y ((-d) • D.first)) :
    d^2 * D.trialGain ≤ ⟪D.P,Shape y⟫_ℝ := by
  rw [trialGain,L2.inner_def,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner _ _).const_mul _) (L2.integrable_inner _ _) ?_
  filter_upwards [D.trial_order he hy,D.P_pos,D.Y_pos,Shape_ae D.Y,Shape_ae y]
    with ξ ho hp ht h₁ h₂
  rw [Real.inner_apply,Real.inner_apply,h₁,h₂,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shape_lower hd hd' ht ho) hp.le

end Datum
end HeatSelection.Switch
