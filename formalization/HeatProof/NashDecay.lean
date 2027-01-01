module

public import HeatProof.DissipateMass

/-!
# Short-time smoothing in dimensions at most three

Maximize the weighted squared norm on a closed interval, applying the
half-time estimate at the maximizing time. This avoids an infinite iteration.

-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

def scale (t : ℝ) : ℝ := t * Real.sqrt t
def fourth (t : ℝ) : ℝ := Real.sqrt (Real.sqrt t)
def nashFactor (g : Geometry) : ℝ := Real.sqrt (2048/unitVolume g)

theorem nashFactor_pos (g : Geometry) : 0 < nashFactor g :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (unitVolume_pos g))

theorem scale_nonneg (ht : 0 ≤ t) : 0 ≤ scale t := mul_nonneg ht (Real.sqrt_nonneg _)
theorem fourth_nonneg (t : ℝ) : 0 ≤ fourth t := Real.sqrt_nonneg _
theorem fourth_continuous : Continuous fourth := continuous_id.sqrt.sqrt

theorem scale_half (ht : 0 ≤ t) : scale t ≤ 4*scale (t/2) := by
  have h : Real.sqrt t ≤ 2*Real.sqrt (t/2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt ht,Real.sq_sqrt (by positivity)]
    linarith
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left h ht]

theorem fourth_half (ht : 0 ≤ t) : 11*fourth (t/2) ≤ 10*fourth t := by
  unfold fourth
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith

namespace LinearHeat

theorem scaled_half (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x)
    (ht : 0 < T) (ht' : T ≤ 1) :
    scale T * ‖y T‖^2 ≤ 1024/unitVolume g * mass x^2 +
      (scale (T/2) * ‖y (T/2)‖^2)/2 := by
  let δ := Real.sqrt T / 8
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1 := by
    unfold δ
    have h := Real.sqrt_le_sqrt ht'
    rw [Real.sqrt_one] at h
    linarith only [h]
  have h₁ := mul_le_mul_of_nonneg_left (hy.half_decay hg hx ht hδ hd) (Real.sqrt_nonneg T)
  have h₂ : δ^2 = T/64 := by unfold δ;rw [div_pow,Real.sq_sqrt ht.le];norm_num
  have h₃ : δ^3 = T*Real.sqrt T/512 := by rw [pow_succ,h₂];unfold δ;ring
  have he : Real.sqrt T * (T * (2*mass x ^ 2 / (δ^3 * unitVolume g))) =
      1024/unitVolume g * mass x^2 := by
    rw [h₃]
    have hv := unitVolume_pos g
    field_simp
    ring
  rw [mul_add,he,h₂] at h₁
  have h₄ : 3*scale T/64 ≤ scale (T/2)/2 := by
    linarith only [scale_half ht.le,scale_nonneg (half_pos ht).le]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg ‖y (T/2)‖)
  unfold scale at h₅ ⊢
  linarith only [h₁,h₅]

theorem scaled (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x) (ht : T ≤ 1) :
    scale T * ‖y T‖^2 ≤ 2048/unitVolume g * mass x^2 := by
  let f (r : ℝ) := scale r * ‖y r‖^2
  have hc : ContinuousOn f (Icc 0 T) :=
    (continuous_id.mul continuous_id.sqrt).continuousOn.mul (hy.continuous.norm.pow 2)
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.nonneg) hc
  apply (hm (right_mem_Icc.mpr hy.nonneg)).trans
  rcases hr.1.eq_or_lt with he|he
  · subst r
    have hv := unitVolume_pos g
    simp only [f,scale,zero_mul]
    positivity
  have hh : f (r/2) ≤ f r := hm (show r/2 ∈ Icc 0 T from ⟨(half_pos he).le,(half_le_self he.le).trans hr.2⟩)
  have h₁ := (hy.restrict hr.1 hr.2).scaled_half hg hx he (hr.2.trans ht)
  change f r ≤ 1024/unitVolume g * mass x^2 + f (r/2)/2 at h₁
  rw [show (2048:ℝ)/unitVolume g = 2*(1024/unitVolume g) by ring]
  linarith only [h₁,hh]

theorem smoothing (hy : LinearHeat T x 0 y) (hg : Allowed g) (hx : Positive x) (ht : T ≤ 1) :
    T*‖y T‖ ≤ nashFactor g * mass x * fourth T := by
  have h₀ := hy.nonneg
  apply (sq_le_sq₀ (by positivity)
    (mul_nonneg (mul_nonneg (nashFactor_pos g).le (mass_nonneg _)) (fourth_nonneg _))).mp
  have hv := unitVolume_pos g
  rw [mul_pow,mul_pow,mul_pow,nashFactor,fourth,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have h := mul_le_mul_of_nonneg_right (hy.scaled hg hx ht) (Real.sqrt_nonneg T)
  unfold scale at h
  rw [show T * Real.sqrt T * ‖y T‖ ^ 2 * Real.sqrt T = T^2 * ‖y T‖^2 by
    rw [show T * Real.sqrt T * ‖y T‖ ^ 2 * Real.sqrt T =
      T * ‖y T‖ ^ 2 * (Real.sqrt T)^2 by ring,Real.sq_sqrt h₀];ring] at h
  exact h

end LinearHeat
end HeatSelection
