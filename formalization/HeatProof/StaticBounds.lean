module

public import HeatProof.StaticReading

/-!
# Uniform bounds for the stationary responses and the tuning quotient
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


def size (g : Geometry) := 1 + (gap g)⁻¹ + smoothSize g (1/gap g) 1

theorem size_one (hg : Allowed g) : 1 ≤ size g := by
  have h := gap_pos hg
  have h' := nashFactor_pos g
  dsimp only [size,smoothSize]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (gap g)⁻¹)).trans
    (le_add_of_nonneg_right (by positivity))

theorem size_pos (hg : Allowed g) : 0 < size g := zero_lt_one.trans_le (size_one hg)

variable {y : H g} {u : U g} {d : ℝ}

theorem stat_norm (he : |ε| ≤ 1) (hy : D.Static ε y u) : ‖y‖ ≤ size g * ‖u‖ := by
  have h := gap_pos D.hg
  have h' := nashFactor_pos g
  have hs := Steady.norm_bound hy (D.static_model he)
  rw [div_eq_inv_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by
    dsimp only [size,smoothSize]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
    (norm_nonneg _))

theorem stat_sup (he : |ε| ≤ 1) (hy : D.Static ε y u) : BoundedBy y (size g * ‖u‖) := by
  have h := gap_pos D.hg
  refine (Steady.bound hy (D.static_model he) le_rfl).mono ?_
  rw [show smoothSize g (‖u‖ / gap g) ‖u‖ = smoothSize g (1/gap g) 1 * ‖u‖ by
    unfold smoothSize; ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)

theorem shape_small (he : |ε| ≤ 1) (hy : D.Static ε y u) :
    ‖Shape y‖ ≤ (size g)^2 * ‖u‖^2 := by
  have hs := D.stat_norm he hy
  rw [← mul_pow]
  exact (shape_product (D.stat_sup he hy)).trans
    (by rw [sq];exact mul_le_mul_of_nonneg_left hs ((norm_nonneg _).trans hs))

theorem readout_bound (he : |ε| ≤ 1) (hy : D.Static ε y u) :
    D.readout y ≤ 2*‖bump D.test‖*size g*‖u‖ := by
  rw [readout,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((shape_norm _).trans (D.stat_norm he hy)) (norm_nonneg _))))
    zero_le_two

def loss (g : Geometry) (m : ℝ) := m*(size g)^2*(size g+1)

theorem readout_upper (he : |ε| ≤ 1) (hy : D.Static ε y u) :
    D.readout y ≤ (D.gain + |ε| *loss g ‖D.mulN‖*‖u‖) * ‖u‖^2 := by
  let z := transfer D.hg u
  have h₁ : ‖y-z‖ ≤ |ε| *((size g)^2 * ‖u‖^2) := by
    rw [D.static_eq.mp hy,sub_right_comm,show transfer D.hg u - z = 0 from sub_self _,
      zero_sub,norm_neg,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((green_norm D.hg _).trans (D.shape_small he hy)) (abs_nonneg _)
  have h₂ : ‖y+z‖ ≤ (size g+1)*‖u‖ := by
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (D.stat_norm he hy) (transfer_le D.hg u))
  have h₃ := ((le_abs_self _).trans (abs_real_inner_le_norm (y+z) (D.mulN (y-z)))).trans
    (mul_le_mul h₂ ((D.mulN.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans h₂))
  rw [D.crossed] at h₃
  unfold z at h₃
  unfold loss
  linarith only [h₃,D.quotient u,D.readout_le y]

end Datum
end HeatSelection.Switch
