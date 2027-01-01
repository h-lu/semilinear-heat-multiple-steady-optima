module

public import HeatProof.Pencil

/-!
# The strict test excludes homogeneous modes on the imaginary axis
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

theorem Harmonic.pair (hx : Harmonic D ν f j x y) (hz : Harmonic D (-ν) k i z w) :
    ⟪x,k⟫_ℝ + ⟪y,i⟫_ℝ = ⟪f,z⟫_ℝ + ⟪j,w⟫_ℝ := by
  have hx₁ : Dirichlet x (D.Q x - (f+ν • y)) := by convert hx.1 using 1;abel
  have hx₂ : Dirichlet y (D.Q y - (j-ν • x)) := by convert hx.2 using 1;abel
  have hz₁ : Dirichlet z (D.Q z - (k-ν • w)) := by convert hz.1 using 1;rw [neg_smul];abel
  have hz₂ : Dirichlet w (D.Q w - (i+ν • z)) := by convert hz.2 using 1;rw [neg_smul];abel
  have hh := D.green hx₁ hz₁
  have hj := D.green hx₂ hz₂
  simp only [inner_sub_right,inner_add_left,inner_sub_left,inner_add_right,
    real_inner_smul_right,real_inner_smul_left] at hh hj
  linarith only [hh,hj]

theorem Harmonic.eq_zero (h : Harmonic D ν 0 0 x y) (hp : Model P) :
    x = 0 ∧ y = 0 :=
  h.unique (by simp [Harmonic,Dirichlet.zero]) hp

theorem imaginary_iff {X : Modes g} :
    Pencil hg D 0 ν 0 X ↔
    Harmonic D ν (inject hg (-cut (du_le_dx hg) X.2.1))
      (inject hg (-cut (du_le_dx hg) X.2.2)) X.1.1 X.1.2 ∧
    Harmonic D (-ν) (D.M X.1.1) (D.M X.1.2) X.2.1 X.2.2 := by
  simp [Pencil,diagonal,coupling,feedbackMap_apply]

theorem FrequencyLower.regular (hp : Model P) {c : ℝ} (hl : FrequencyLower hp.geometry D c)
    (hc : 0 < c) : RegularLine hp.geometry D 0 := by
  rintro ν ⟨⟨x,y⟩,⟨z,w⟩⟩ h
  obtain ⟨hx,hz⟩ := imaginary_iff.mp h
  have he := hx.pair hz
  have hh := hl hx
  simp only [map_neg,inner_neg_left,inject_inner,real_inner_self_eq_norm_sq] at he
  simp only [norm_neg] at hh
  have h₀ : ‖cut (du_le_dx hp.geometry) z‖^2 + ‖cut (du_le_dx hp.geometry) w‖^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [he,hh]) hc
  have hb {r s : ℝ} (h : r^2 + s^2 ≤ 0) : r = 0 ∧ s = 0 := by
    constructor <;> nlinarith only [h,sq_nonneg r,sq_nonneg s]
  obtain ⟨h₁,h₂⟩ := hb h₀
  simp only [norm_eq_zero] at h₁ h₂
  simp only [h₁,h₂,neg_zero,map_zero] at hx
  obtain ⟨rfl,rfl⟩ := hx.eq_zero hp
  simp only [map_zero] at hz
  obtain ⟨rfl,rfl⟩ := hz.eq_zero hp
  rfl

end HeatSelection
