module

public import HeatProof.ComplexPole

/-!
# Symplectic form and Green identity for the Hamiltonian domain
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


def symp (X Y : E g) := ⟪X.1,Y.2⟫_ℝ - ⟪X.2,Y.1⟫_ℝ

def dual (X : E g) : E g →L[ℝ] ℝ :=
  (innerSL ℝ X.1).comp (ContinuousLinearMap.snd ℝ _ _) -
    (innerSL ℝ X.2).comp (ContinuousLinearMap.fst ℝ _ _)

theorem dual_apply (X Y : E g) : dual X Y = symp X Y := rfl

theorem symp_cont : Continuous (fun p : E g × E g => symp p.1 p.2) := by
  unfold symp; fun_prop

theorem symp_skew (X Y : E g) : symp X Y = -symp Y X := by
  rw [symp,symp,real_inner_comm,real_inner_comm Y.1 X.2,neg_sub]

@[simp] theorem symp_zero (X : E g) : symp X 0 = 0 := by simp [symp]
@[simp] theorem zero_symp (X : E g) : symp 0 X = 0 := by simp [symp]
@[simp] theorem symp_self (X : E g) : symp X X = 0 := by rw [symp,real_inner_comm,sub_self]

theorem symp_add (X Y Z : E g) : symp X (Y+Z) = symp X Y+symp X Z := map_add (dual X) _ _
theorem symp_sub (X Y Z : E g) : symp X (Y-Z) = symp X Y-symp X Z := map_sub (dual X) _ _
theorem symp_smul (X Y : E g) (r : ℝ) : symp X (r • Y) = r*symp X Y := map_smul (dual X) _ _

theorem add_symp (X Y Z : E g) : symp (X+Y) Z = symp X Z+symp Y Z := by
  rw [symp_skew,symp_add,symp_skew Z X,symp_skew Z Y]; ring

theorem sub_symp (X Y Z : E g) : symp (X-Y) Z = symp X Z-symp Y Z := by
  rw [symp_skew,symp_sub,symp_skew Z X,symp_skew Z Y]; ring

theorem smul_symp (X Y : E g) (r : ℝ) : symp (r • X) Y = r*symp X Y := by
  rw [symp_skew,symp_smul,symp_skew Y X]; ring

def Symplectic (V : Mat g) : Prop :=
  ∀ ⦃X Y Z F⦄, Graph V X Y → Graph V Z F → symp X F = symp Z Y

theorem symmetric (hg : Allowed g) {Q M : Op g} (hq : Diagonal Q) (hm : Diagonal M) :
    Symplectic (blocks hg Q M) := by
  intro X Y Z F h k
  have h₁ := h.1.symm_inner k.2
  have h₂ := k.1.symm_inner h.2
  simp only [blocks_apply,inner_sub_right,inner_sub_left,inner_add_right] at h₁ h₂
  have hi : Diagonal (inside hg) := ⟨_,inside_ae _⟩
  unfold symp
  rw [← hq.symm] at h₁ h₂
  rw [← hm.symm,real_inner_comm Z.1] at h₁
  rw [hi.symm,real_inner_comm (inside hg Z.2),real_inner_comm Z.2 Y.1] at h₁
  rw [real_inner_comm X.2 F.1] at h₂
  linarith only [h₁,h₂]

theorem frame_sym (hg : Allowed g) {P : Problem g} {a p : H g} (J : Linearized P a p) :
    Symplectic (frame hg J) := symmetric hg ⟨_,J.potential⟩ ⟨_,J.weight⟩

end Spectral
end HeatSelection.Switch
