module

public import HeatProof.ChordLoss

/-!
# A uniform lower bound for the energy of the chord
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


namespace Loss

theorem upper {n v C T d a B : ℝ} (hd : 0 < d) (hn : 0 ≤ n)
    (hc : n ≤ C) (hv : |v| ≤ T) (ha : |a| ≤ B) (z : ℝ) :
    value n v (d*a) (z*a) ≤ adjustment z d*value n v (d*a) (d*a) +
      ((z*(z-d))^2*((3*C+2*T)*B^2))*a^2 := by
  have hC := hn.trans hc
  have hT := (abs_nonneg _).trans hv
  have hh : |tilt n v (d*a)| ≤ C+T := by
    unfold tilt
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hn]
    exact add_le_add ((mul_le_of_le_one_right hn (secant_bound _)).trans hc) hv
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (secant_dist (z*a) (d*a)) 2
  rw [sq_abs,sq_abs] at h₁
  have h₂ := mul_le_mul hh (inc_error (d*a) (z*a)) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have he := mul_le_mul hc h₁ (sq_nonneg _) hC
  have hj := (le_abs_self _).trans h₂
  have hl : n*(secant (z*a)-secant (d*a))^2+
      2*tilt n v (d*a)*(secant (z*a)-secant (d*a)-increment (d*a)*(z*a-d*a)) ≤
      (3*C+2*T)*(z*a-d*a)^2 := by linarith only [he,hj]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  rw [axial _ _ _ _ _ hd,adjustment]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left hl (sq_nonneg (z*a))).trans
  linarith only [mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (z*(z-d))^2*(3*C+2*T)*a^2 by positivity)]

end Loss

namespace Datum.Bounds
variable {D : Datum g} {b : Bounds D} {w : D.Well}

def floorFactor (b : Bounds D) := (3*ceilingN D+2*b.top)*(size g)^2

theorem floor_pos (b : Bounds D) : 0 < floorFactor b := by
  have hn := ceilingN_pos D
  have ht := b.top_pos
  have hs := size_pos D.hg
  unfold floorFactor
  positivity

namespace Fits
variable (h : b.Fits w)
include h

theorem loss_upper (z : ℝ) :
    w.loss (z • w.A) ≤ ((z*(z-w.d))^2*floorFactor b)*‖w.A‖^2 := by
  let t := (z*(z-w.d))^2*floorFactor b
  let j := Loss.adjustment z w.d
  have hi := (h.integrable w.a).const_mul j
  have ht := (L2.integrable_inner (𝕜 := ℝ) w.A w.A).const_mul t
  have he := integral_mono_ae (h.integrable (z • w.A)) (hi.add ht) (by
    filter_upwards [w.a_ae,w.A_sup,n_upper w,h.v_bound,Lp.coeFn_smul z w.A]
      with ξ ha hA hn hv hz
    have hv' := hv.trans (mul_le_of_le_one_left b.top_pos.le
      ((le_abs_self w.ε).trans w.range.modulus))
    simp only [Well.density,ha,hz,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Real.inner_apply,← sq]
    exact Loss.upper w.d_pos (w.n_nn ξ) hn hv' hA z)
  simp only [Pi.add_apply] at he
  rw [integral_add hi ht,integral_const_mul,integral_const_mul,← L2.inner_def,
    real_inner_self_eq_norm_sq] at he
  have hh := h.tie
  rw [Well.loss] at hh
  rw [hh,mul_zero,zero_add] at he
  exact he

theorem chord_lower (z : ℝ) :
    -(floorFactor b*(size g)^2/2)*(z*(z-w.d))^2 ≤
      w.params.hamilton (w.chord z) (w.residual z) := by
  have hh := (h.loss_upper z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) w.A_norm 2)
    (mul_nonneg (sq_nonneg _) (floor_pos b).le))
  rw [h.chord_energy]
  linarith only [hh]

end Fits
end Datum.Bounds
end HeatSelection.Switch
