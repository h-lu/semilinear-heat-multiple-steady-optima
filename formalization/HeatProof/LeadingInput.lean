module

public import HeatProof.RayleighTop

/-!
# Euler equation and sign of a principal input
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


def back (x : H g) := greenMap D.hg (D.threshold • D.mulN x)

def iterate (u : U g) := cut (du_le_dx D.hg) (D.back (transfer D.hg u))

theorem pairing (u v : U g) :
    ⟪u,D.iterate v⟫_ℝ = D.threshold * ⟪transfer D.hg u,D.mulN (transfer D.hg v)⟫_ℝ := by
  rw [iterate,back,← transfer_inner,real_inner_smul_right]

theorem polarized (x y : H g) :
    D.moment (x+y) = D.moment x + 2 * ⟪x,D.mulN y⟫_ℝ + D.moment y := by
  simp only [moment,map_add,inner_add_left,inner_add_right]
  rw [real_inner_comm _ y,D.mulN_ae.symm]
  ring

theorem crossed (x y : H g) :
    ⟪x+y,D.mulN (x-y)⟫_ℝ = D.moment x - D.moment y := by
  simp only [moment,map_sub,inner_add_left,inner_sub_right]
  rw [real_inner_comm _ y,D.mulN_ae.symm]
  ring

theorem leading {u : U g} (hu : D.Principal u) : D.iterate u = u := by
  have h (v : U g) : 0 ≤ ‖v‖^2 + 2 * ⟪v,u-D.iterate u⟫_ℝ := by
    have ht := D.base_le (v+u)
    rw [map_add,D.polarized,norm_add_sq_real,hu.1] at ht
    rw [inner_sub_right,D.pairing]
    linarith only [ht,hu.2,mul_nonneg D.threshold_pos.le (D.moment_nonneg (transfer D.hg v))]
  specialize h (-(u-D.iterate u))
  rw [norm_neg,inner_neg_left,real_inner_self_eq_norm_sq] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp
    (by nlinarith only [h,sq_nonneg ‖u-D.iterate u‖]))).symm

theorem maximizer_sign {u : U g} (hu : D.threshold * D.moment (transfer D.hg u) = ‖u‖^2) : magnitude u = u ∨ magnitude u = -u := by
  by_contra! h
  have h₁ : ∀ᵐ ξ ∂du g, 0 ≤ (magnitude u + u) ξ := by
    filter_upwards [magnitude_ae u,Lp.coeFn_add (magnitude u) u] with ξ ha hb
    rw [hb,Pi.add_apply,ha]
    linarith only [neg_le_abs (u ξ)]
  have h₂ : ∀ᵐ ξ ∂du g, 0 ≤ (magnitude u - u) ξ := by
    filter_upwards [magnitude_ae u,Lp.coeFn_sub (magnitude u) u] with ξ ha hb
    rw [hb,Pi.sub_apply,ha]
    exact sub_nonneg.mpr (le_abs_self _)
  have hp := D.weighted_input h₁ (mt eq_neg_of_add_eq_zero_left h.2) h₂
    (sub_ne_zero.mpr h.1)
  rw [map_add,map_sub,D.crossed,sub_pos] at hp
  have h₃ := D.base_le (magnitude u)
  rw [magnitude_norm] at h₃
  exact (mul_lt_mul_of_pos_left hp D.threshold_pos).not_ge (h₃.trans_eq hu.symm)

theorem sign {u : U g} (hu : D.Principal u) : magnitude u = u ∨ magnitude u = -u :=
  D.maximizer_sign (by rw [hu.1,hu.2,one_pow])

theorem principal_neg {u : U g} (hu : D.Principal u) : D.Principal (-u) := by
  rw [Principal,norm_neg,map_neg,moment,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  exact hu

theorem oriented : ∃ u, D.Principal u ∧ ∀ᵐ ξ ∂du g, 0 ≤ u ξ := by
  obtain ⟨u,hu⟩ := D.principal_exists
  refine ⟨magnitude u,?_,?_⟩
  · rcases D.sign hu with h|h
    · rwa [h]
    rw [h]
    exact D.principal_neg hu
  filter_upwards [magnitude_ae u] with ξ he using (abs_nonneg _).trans_eq he.symm

end Datum
end HeatSelection.Switch
