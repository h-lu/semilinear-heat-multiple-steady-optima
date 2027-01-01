module

public import HeatProof.PencilShift

/-!
# Bounded normalized witnesses to failure of the strict frequency test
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

def harmonicCost (D : Linearized P a p) (u v : U g) (x y : H g) :=
  ‖u‖^2 + ‖v‖^2 + (⟪x,D.M x⟫_ℝ + ⟪y,D.M y⟫_ℝ)

theorem linear_weight_bound (L : H g →L[ℝ] H g) (x : H g) :
    |⟪x,L x⟫_ℝ| ≤ ‖L‖ * ‖x‖^2 := by
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (L.le_opNorm x) (norm_nonneg _)).trans_eq ?_)
  ring

theorem normalize_fail {c : ℝ} (h : ¬ FrequencyLower hg D c) (hc : c ≤ 1/2) :
    ∃ (ν : ℝ) (u v : U g) (x y : H g), Harmonic D ν (inject hg u) (inject hg v) x y ∧
      ‖x‖^2 + ‖y‖^2 = 1 ∧ ‖u‖^2+‖v‖^2 ≤ 2*‖D.M‖ ∧
      harmonicCost D u v x y ≤ c*(‖u‖^2+‖v‖^2) := by
  unfold FrequencyLower at h
  push Not at h
  obtain ⟨ν,u,v,x,y,hxy,he⟩ := h
  have hb := mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖))
  have h₁ := (abs_le.mp (linear_weight_bound D.M x)).1
  have h₂ := (abs_le.mp (linear_weight_bound D.M y)).1
  have hi : ‖u‖^2+‖v‖^2 < 2*‖D.M‖*(‖x‖^2+‖y‖^2) := by linarith only [he,hb,h₁,h₂]
  have hj : 0 < ‖x‖^2+‖y‖^2 :=
    pos_of_mul_pos_right ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hi) (by positivity)
  let r := (Real.sqrt (‖x‖^2+‖y‖^2))⁻¹
  have hr : r^2*(‖x‖^2+‖y‖^2) = 1 := by
    unfold r
    rw [inv_pow,Real.sq_sqrt hj.le,inv_mul_cancel₀ hj.ne']
  refine ⟨ν,r • u,r • v,r • x,r • y,by rw [map_smul,map_smul];exact hxy.smul r,?_,?_,?_⟩
  · simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_add,hr]
  · simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← mul_add]
    refine (mul_le_mul_of_nonneg_left hi.le (sq_nonneg r)).trans_eq ?_
    rw [mul_left_comm,hr,mul_one]
  simp only [harmonicCost,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left he.le (sq_nonneg r)]

theorem Harmonic.rotate (h : Harmonic D ν (inject hg u) (inject hg v) x y) :
    Harmonic D ν (inject hg v) (inject hg (-u)) y (-x) := by
  have h₁ := h.2
  have h₂ := h.1.smul (-1)
  rw [neg_one_smul,neg_one_smul] at h₂
  unfold Harmonic
  rw [map_neg,map_neg,smul_neg,sub_neg_eq_add]
  exact ⟨h₁,by convert h₂ using 1;abel⟩

theorem Harmonic.freq_compact {C : ℝ} (hg : Allowed g) (D : Linearized P a p) (_hC : 0 ≤ C) :
    ∃ K : Set (ℝ × H g × H g), IsCompact K ∧
    ∀ ⦃ν : ℝ⦄ ⦃u v : U g⦄ ⦃x y : H g⦄, Harmonic D ν (inject hg u) (inject hg v) x y →
      ‖x‖^2+‖y‖^2 = 1 → ‖u‖^2+‖v‖^2 ≤ C → (ν,x,y) ∈ K := by
  have hk := poisson_image_compact hg (‖D.Q‖ * 1 + 3*Real.sqrt C)
  refine ⟨_,(isCompact_Icc (a := -Real.sqrt C) (b := Real.sqrt C)).prod (hk.prod hk),?_⟩
  intro ν u v x y h he hu
  have hh := h.high
  rw [he,mul_one,LinearIsometry.norm_map,LinearIsometry.norm_map] at hh
  have hw := h.compact hg (K := Real.sqrt C) (R := 1)
    (by rw [LinearIsometry.norm_map];exact Real.le_sqrt_of_sq_le (by linarith only [hu,sq_nonneg ‖v‖]))
    (by rw [LinearIsometry.norm_map];exact Real.le_sqrt_of_sq_le (by linarith only [hu,sq_nonneg ‖u‖]))
    (by nlinarith only [he,sq_nonneg ‖y‖]) (by nlinarith only [he,sq_nonneg ‖x‖])
  exact ⟨abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs];exact hh.trans hu)),hw⟩

end HeatSelection
