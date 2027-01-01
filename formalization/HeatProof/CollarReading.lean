module

public import HeatProof.PointResponse

/-!
# Quantitative readings of steady and variational profiles
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {ι : Type} {d M C k : ℝ} {n m : ℕ} {a b c e : ι → ℝ}
    {u v w h f j p q z y : ι → ℝ → ℝ}
variable {R η θ T L H : ℝ} {κ : Kernels} {A B : Side → ι → ℝ}

def reading (κ : Kernels) (η θ M : ℝ) (u : ℝ → ℝ) :=
  θ*20*probeAt κ.fifth 5 η u+M*103950*probeAt κ.high 11 η u

theorem Kernels.readings (κ : Kernels) (R η θ M : ℝ) (u : ℝ → ℝ) :
    κ.reward R η θ M u =
      (reading κ η θ M (face .right R u)+reading κ η θ M (face .left R u))/2 := by
  rw [show face .right R u = plus R u from rfl,show face .left R u = minus R u from rfl]
  unfold reading reward low eleventh both
  ring

theorem Collar.readings (κ : Kernels) (T : ℝ) (hu : Collar d u a b c)
    (hc : ∀ i, ContinuousOn (u i) (Icc 0 d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ι) ⦃θ M η : ℝ⦄, |θ| ≤ T → 0 < η → η ≤ 1 →
      2*η ≤ d → |M| *η ≤ 1 →
      |reading κ η θ M (u i) - θ*b i| ≤ K* |c i| *η := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,h₁⟩ := κ.low_spec.estimate_poly (.inl rfl)
  obtain ⟨E,hE,h₂⟩ := κ.high_spec.estimate_poly (.inr rfl)
  refine ⟨(|T| *20*D+103950*E)*C,by positivity,?_⟩
  intro i θ M η ht hη hη' hd hm
  obtain ⟨L,hl⟩ := h i
  have hp : ∀ t ∈ Icc 0 d, |u i t-oddPolynomial (a i) 0 (b i/20) 0 L 0 t| ≤
      C* |c i| *t^13 := by
    intro t ht
    rw [show u i t-oddPolynomial (a i) 0 (b i/20) 0 L 0 t =
      u i t - a i*t - b i/20*t^5 - L*t^9 by unfold oddPolynomial;ring]
    exact hl t ht
  have hf := h₁ hη hη' hd (by positivity) (hc i) hp
  have hh := h₂ hη hη' hd (by positivity) (hc i) hp
  norm_num at hf hh
  rw [reading,show θ*20*probeAt κ.fifth 5 η (u i)+M*103950*probeAt κ.high 11 η (u i)-θ*b i =
    θ*20*(probeAt κ.fifth 5 η (u i)-b i/20)+M*103950*probeAt κ.high 11 η (u i) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul (M*103950),abs_mul M,abs_of_pos (by norm_num : (0:ℝ)<20),
    abs_of_pos (by norm_num : (0:ℝ)<103950)]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (ht.trans (le_abs_self _))
    (by norm_num : (0:ℝ) ≤ 20)) hf (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hη' (show 0 ≤ |T| *D*C* |c i| *η by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ E*C* |c i| *η by positivity)]

end HeatSelection.Cubic
