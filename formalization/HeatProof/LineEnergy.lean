module

public import HeatProof.IntervalInput

/-!
# Gradient estimates in real coordinates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}

def grad (R : ℝ) (v : ℝ → ℝ) := ∫ x, v x^2 ∂dt (-R) R

theorem grad_nonneg (R : ℝ) (v : ℝ → ℝ) : 0 ≤ grad R v :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem Line.modulus_le (he : Line F u v f) (hK : grad R v ≤ K)
    (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) (hst : s ≤ t) :
    dist (u s) (u t)^2 ≤ dist s t*K := by
  have hm := dt_mono hs.1 ht.2
  rw [dist_comm,dist_eq_norm,he.first.sub_eq_integral ht hs,← dt_integral hst,
    dist_comm s,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),← dt_univ hst]
  have h := integral_sq_le ((dt_memLp he.derivative 2).mono_measure hm)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  refine (integral_mono_measure hm (Eventually.of_forall fun _ => sq_nonneg _)
      (norm_sq_integrable (dt_memLp he.derivative 2))).trans ?_
  simpa only [Real.norm_eq_abs,sq_abs,grad] using hK

theorem Line.modulus (he : Line F u v f) (hK : grad R v ≤ K)
    (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) :
    dist (u s) (u t)^2 ≤ dist s t*K := by
  rcases le_total s t with h|h
  · exact he.modulus_le hK hs ht h
  rw [dist_comm,dist_comm s]
  exact he.modulus_le hK ht hs h

theorem Line.spread (he : Line F u v f) (hK : grad R v ≤ K)
    (ht : t ∈ Icc (-R) R) : |u t| ≤ √(2*R*K) := by
  have h := he.modulus_le hK (left_mem_Icc.mpr (neg_le_self he.positive.le)) ht ht.1
  rw [he.left,dist_zero_left,Real.norm_eq_abs,dist_comm,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
  exact Real.le_sqrt_of_sq_le (h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [ht.2]) ((grad_nonneg R v).trans hK)))

theorem Line.work (he : Line F u v f) (hb : ∀ t ∈ Icc (-R) R, |w t| ≤ C) (hc : 0 ≤ C) :
    |∫ t, w t*applied F t ∂dt (-R) R| ≤ C*amount F := by
  have hi := ((applied_mem he.geom F).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).abs
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := fun t => w t*applied F t)
    (hi.const_mul C) ?_).trans ?_
  · filter_upwards [dt_ae_closed (-R) R] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (applied_L1 he.geom _) hc

theorem Line.test (he : Line F u v f) (hw : ContinuousOn w (Icc (-R) R)) :
    (∫ t, w t*(f t-applied F t) ∂dt (-R) R) =
      (∫ t, w t*f t ∂dt (-R) R) - ∫ t, w t*applied F t ∂dt (-R) R := by
  simp only [mul_sub]
  exact integral_sub (dt_cont_int (hw.mul he.regular))
    ((dt_memLp hw 2).integrable_mul (applied_mem he.geom F))

theorem Line.energy (he : Line F u v f) :
    grad R v + (∫ t, u t*f t ∂dt (-R) R) =
      ∫ t, u t*applied F t ∂dt (-R) R := by
  have h := he.first.prod_change he.second (neg_le_self he.positive.le)
  rw [he.test he.continuous,he.left,he.right,zero_mul,zero_mul,sub_zero] at h
  simp only [grad,sq]
  linarith only [h]

end HeatSelection.Cubic
