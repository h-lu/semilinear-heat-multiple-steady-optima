module

public import HeatProof.FirstVariation

/-!
# Quantitative decrease from an admissible input variation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

variable {p q l w : Path g} {hp : Model P} {A N : ℝ}

def descend (hg : Allowed g) (u : Input g) (p : Path g) (d : ℝ) :=
  u - d • controlGradient hg u p

theorem descend_mem (hg : Allowed g) (hu : MemLp u 2 (dt 0 T))
    (cp : ContinuousOn p (Icc 0 T)) (d : ℝ) :
    MemLp (descend hg u p d) 2 (dt 0 T) :=
  hu.sub ((gradient_mem hg hu cp).const_smul d)

theorem descend_le (hg : Allowed g) (hu : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M)
    (ha : ∀ r ∈ Icc 0 T, BoundedBy (p r) A) {d : ℝ} (hd : d ∈ Icc 0 1) :
    ∀ᵐ r ∂dt 0 T, ‖descend hg u p d r‖ ≤ 2*M + A*‖ones g‖ := by
  filter_upwards [hu,dt_ae_closed 0 T] with r hr ht
  have h₁ := (norm_cut_le (du_le_dx hg) _).trans (ha _ ht).norm_le
  have h₂ := (norm_add_le _ _).trans (add_le_add hr h₁)
  simp only [descend,controlGradient,Pi.sub_apply,Pi.smul_apply]
  refine (norm_sub_le _ _).trans (add_le_add hr ?_ |>.trans (show M+(M+A*‖ones g‖) ≤ _ by
    linarith))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd.2).trans h₂

variable {d : ℝ}

theorem Backward.descent (hb : Backward hp T y p q l)
    (hy : Heat P T x u y) (hz : Heat P T x (descend hp.geometry u p d) z)
    (ht : TaylorBound P R L) (hl : 0 ≤ L) (ha : 0 ≤ A)
    (hA : ∀ r ∈ Icc 0 T, BoundedBy (p r) A)
    (hc : ∀ r ∈ Icc 0 T, BoundedBy (y r) R) (hx : ∀ r ∈ Icc 0 T, BoundedBy (z r) R) :
    cost P T (descend hp.geometry u p d) z - cost P T u y ≤
      (-d + (1/2 + (P.β/2+A*L)/gap g^2)*d^2) *
      (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) := by
  have hi := hb.increment hy hz ht hA hc hx
  have hq := hz.gain_zero hy hp
  have he (r : ℝ) :
      descend hp.geometry u p d r - u r = (-d) • controlGradient hp.geometry u p r := by
    simp [descend]
  simp only [sub_self,inner_zero_right,he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,
    real_inner_smul_right,real_inner_self_eq_norm_sq,integral_const_mul] at hi hq
  have h₂ := add_nonneg (half_pos hp.beta_pos).le (mul_nonneg ha hl)
  have h₃ := sq_pos_of_pos (gap_pos hp.geometry)
  refine hi.trans ?_
  have h₄ := mul_le_mul_of_nonneg_left ((le_div_iff₀' h₃).mpr hq) h₂
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₄]

end HeatSelection
