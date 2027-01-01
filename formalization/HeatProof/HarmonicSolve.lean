module

public import HeatProof.Harmonics

/-!
# An everywhere defined inverse at every real frequency
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}

namespace Linearized
variable (D : Linearized P a p)

theorem inverse_exists (hp : Model P) (ha : BoundedBy a R) :
    ∃ F : H g →L[ℝ] H g, ∀ f, Dirichlet (F f) (D.Q (F f) - f) := by
  obtain ⟨_,Q,hQ⟩ := D.potential_eq hp ha
  choose Y hY using Q.elliptic hp.geometry a
  have hy f : Dirichlet (Y f) (D.Q (Y f) - f) := hQ (Y f) ▸ hY f
  have hu (x y f : H g) (hx : Dirichlet x (D.Q x - f))
      (h : Dirichlet y (D.Q y - f)) : x = y :=
    Q.unique hp.geometry (by rw [← hQ];exact hx) (by rw [← hQ];exact h)
  let F : H g →ₗ[ℝ] H g :=
    { toFun := Y
      map_add' := by
        intro x y
        apply hu _ _ _ (hy _)
        rw [map_add,add_sub_add_comm]
        exact (hy x).add (hy y)
      map_smul' := by
        intro c x
        change Y (c • x) = c • Y x
        apply hu _ _ _ (hy _)
        rw [map_smul,← smul_sub]
        exact (hy x).smul c }
  have hL (f : H g) : ‖F f‖ ≤ (gap g)⁻¹ * ‖f‖ :=
    (le_inv_mul_iff₀ (gap_pos hp.geometry)).mpr (Q.gain hp.geometry (hY f))
  exact ⟨F.mkContinuous _ hL,hy⟩

theorem green (hx : Dirichlet x (D.Q x - f)) (hy : Dirichlet y (D.Q y - j)) :
    ⟪x,j⟫_ℝ = ⟪f,y⟫_ℝ := by
  have h := hx.symm_inner hy
  rw [inner_sub_left,inner_sub_right,D.potential.symm x y] at h
  exact (sub_right_inj.mp h)

theorem harmonic_solve (hp : Model P) (ha : BoundedBy a R) (ν : ℝ) (f j : H g) :
    ∃ x y, Harmonic D ν f j x y := by
  obtain ⟨F,hF⟩ := D.inverse_exists hp ha
  let L := ContinuousLinearMap.id ℝ (H g) + ν^2 • F.comp F
  let B := (innerSL ℝ).comp L
  have hc : IsCoercive B := by
    refine ⟨1,one_pos,fun u => ?_⟩
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u + ν^2 • F (F u),u⟫_ℝ
    rw [one_mul,← sq,inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left,
      D.green (hF (F u)) (hF u),real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨x,hx⟩ := hc.continuousLinearEquivOfBilin.surjective (F f + ν • F (F j))
  have h : x + ν^2 • F (F x) = F f + ν • F (F j) := by
    apply ext_inner_right ℝ
    intro w
    exact (hc.continuousLinearEquivOfBilin_apply x w).symm.trans (by rw [hx])
  let y := F (j - ν • x)
  have he : F (f + ν • y) = x := by
    unfold y
    simp only [map_add,map_smul,map_sub,smul_sub,smul_smul]
    rw [← add_sub_assoc,← h,sq,add_sub_cancel_right]
  have hd := hF (f + ν • y)
  rw [he] at hd
  refine ⟨x,y,?_,?_⟩
  · convert hd using 1
    abel
  · convert hF (j-ν • x) using 1
    unfold y
    abel

end Linearized

end HeatSelection
