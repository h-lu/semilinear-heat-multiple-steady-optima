module

public import HeatProof.HarmonicSolve

/-!
# Uniform and high-frequency estimates on the actual resolvent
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

namespace Harmonic

theorem sub {b c : H g} (hx : Harmonic D ν f j x y) (hz : Harmonic D ν b c z w) :
    Harmonic D ν (f-b) (j-c) (x-z) (y-w) := by
  have h₁ := hx.1.sub hz.1
  have h₂ := hx.2.sub hz.2
  unfold Harmonic
  rw [map_sub,map_sub,smul_sub,smul_sub]
  exact ⟨by convert h₁ using 1;abel,by convert h₂ using 1;abel⟩

theorem energy (h : Harmonic D ν f j x y) (hp : Model P) :
    gap g * (‖x‖^2 + ‖y‖^2) ≤ ⟪x,f⟫_ℝ + ⟪y,j⟫_ℝ := by
  have h₁ := h.1.energy hp.geometry
  have h₂ := h.2.energy hp.geometry
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right] at h₁
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_comm x y] at h₂
  linarith only [h₁,h₂,D.positive hp x,D.positive hp y]

theorem unique (h : Harmonic D ν f j x y) (h' : Harmonic D ν f j z w) (hp : Model P) :
    x = z ∧ y = w := by
  have he := (h.sub h').energy hp
  simp only [sub_self,inner_zero_right,zero_add] at he
  have hn := (mul_le_mul_iff_right₀ (gap_pos hp.geometry)).mp (he.trans_eq (mul_zero _).symm)
  constructor
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hn,sq_nonneg ‖y-w‖]) (sq_nonneg _))))
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hn,sq_nonneg ‖x-z‖]) (sq_nonneg _))))

theorem gain (h : Harmonic D ν f j x y) (hp : Model P) :
    (gap g)^2 * (‖x‖^2 + ‖y‖^2) ≤ ‖f‖^2 + ‖j‖^2 := by
  have hh := (h.energy hp).trans (add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _))
  linarith only [mul_le_mul_of_nonneg_left hh (gap_pos hp.geometry).le,
    sq_nonneg (gap g*‖x‖-‖f‖),sq_nonneg (gap g*‖y‖-‖j‖)]

theorem high (h : Harmonic D ν f j x y) :
    ν^2 * (‖x‖^2 + ‖y‖^2) ≤ ‖f‖^2 + ‖j‖^2 := by
  have hx : Dirichlet x (D.Q x - (f + ν • y)) := by convert h.1 using 1;abel
  have hy : Dirichlet y (D.Q y - (j - ν • x)) := by convert h.2 using 1;abel
  have he := D.green hx hy
  rw [inner_sub_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have h₁ := sq_nonneg ‖f + ν • y‖
  have h₂ := sq_nonneg ‖j - ν • x‖
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₁
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_comm x j] at h₂
  linarith only [h₁,h₂,congrArg (fun r : ℝ => ν*r) he]

end Harmonic

theorem resolvent_unique {U₀ : UC g} {X Y : HC g} (hp : Model P)
    (D : Linearized P a p) (hx : Resolvent P a ν U₀ X) (hy : Resolvent P a ν U₀ Y) : X = Y := by
  rw [← combine_parts U₀,← combine_parts X,← harmonic_iff D hp.geometry] at hx
  rw [← combine_parts U₀,← combine_parts Y,← harmonic_iff D hp.geometry] at hy
  obtain ⟨hr,hi⟩ := hx.unique hy hp
  rw [← combine_parts X,hr,hi,combine_parts]

end HeatSelection
