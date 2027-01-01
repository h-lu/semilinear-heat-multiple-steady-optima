module

public import HeatProof.SymplecticExclusion

/-!
# Control of the imaginary frequency in the Hamiltonian graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {X Y Z F : E g} {hg : Allowed g} {r t : ℝ}


def Osc (V : Mat g) (ν : ℝ) (X Y f j : E g) : Prop :=
  Graph V X (f-ν • Y) ∧ Graph V Y (j+ν • X)

def dot (X Y : E g) := ⟪X.1,Y.1⟫_ℝ + ⟪X.2,Y.2⟫_ℝ

theorem dot_sq (X : E g) : ‖X‖^2 ≤ dot X X := by
  rw [Prod.norm_def,dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rcases max_choice ‖X.1‖ ‖X.2‖ with h|h <;> rw [h] <;>
    first | exact le_add_of_nonneg_right (sq_nonneg _) | exact le_add_of_nonneg_left (sq_nonneg _)

theorem dot_le (X Y : E g) : |dot X Y| ≤ 2*‖X‖*‖Y‖ := by
  rw [dot,two_mul,add_mul]
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_fst_le X)
    (norm_fst_le Y) (norm_nonneg _) (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le X)
    (norm_snd_le Y) (norm_nonneg _) (norm_nonneg _)))

namespace Osc
variable {ν : ℝ} {f j : E g}

theorem frequency (h : Osc V ν X Y f j) :
    ν*(dot X X+dot Y Y) = dot (f-V X) Y - dot X (j-V Y) := by
  have h₁ := h.1.1.symm_inner h.2.1
  have h₂ := h.1.2.symm_inner h.2.2
  simp only [Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right] at h₁ h₂
  simp only [dot,Prod.fst_sub,Prod.snd_sub,inner_sub_left,inner_sub_right]
  linarith only [h₁,h₂]

theorem unit (h : Osc V ν X Y f j) (hX : ‖(X,Y)‖ = 1) (hf : ‖(f,j)‖ ≤ 1) :
    |ν| ≤ 4*(1+‖V‖) := by
  have hx : ‖X‖ ≤ 1 := (norm_fst_le _).trans_eq hX
  have hy : ‖Y‖ ≤ 1 := (norm_snd_le _).trans_eq hX
  have hu : 1 ≤ dot X X+dot Y Y := by
    rw [Prod.norm_def] at hX
    rcases max_choice ‖X‖ ‖Y‖ with he|he <;> rw [he] at hX <;>
      nlinarith only [dot_sq X,dot_sq Y,sq_nonneg ‖X‖,sq_nonneg ‖Y‖,congrArg (·^2) hX]
  have hb (x y : E g) (ha : ‖x‖ ≤ 1) (hb : ‖y‖ ≤ 1) : ‖y-V x‖ ≤ 1+‖V‖ :=
    (norm_sub_le _ _).trans (add_le_add hb ((V.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ha)))
  apply (le_mul_of_one_le_right (abs_nonneg ν) hu).trans
  rw [← abs_of_nonneg (zero_le_one.trans hu),← abs_mul,h.frequency]
  apply (abs_sub _ _).trans
  apply (add_le_add (dot_le _ _) (dot_le _ _)).trans
  have ha := hb X f hx ((norm_fst_le _).trans hf)
  have hb' := hb Y j hy ((norm_snd_le _).trans hf)
  linarith only [ha,hb',mul_le_of_le_one_right (norm_nonneg (f-V X)) hy,
    mul_le_of_le_one_left (norm_nonneg (j-V Y)) hx]

end Osc
end Spectral
end HeatSelection.Switch
