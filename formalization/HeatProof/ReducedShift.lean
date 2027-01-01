module

public import HeatProof.ShiftGraph

/-!
# The real reduced inverse of an algebraically simple Dirichlet eigenvalue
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


theorem reduced (hg : Allowed g) {e : E g} {φ : E g →L[ℝ] ℝ}
    (he : Graph V e 0) (hp : φ e = 1)
    (hk : ∀ X, Graph V X 0 → X = φ X • e)
    (hφ : ∀ X Y, Graph V X Y → φ Y = 0) :
    ∃ R : Mat g, R e = 0 ∧ (∀ Y, φ (R Y) = 0) ∧
      ∀ X Y, Graph V X Y ↔ φ Y = 0 ∧ X = φ X • e + R Y := by
  let B : Mat g := φ.smulRight e
  have hB (X : E g) : B X = φ X • e := rfl
  have hu : IsUnit (1+G hg*(V+B)) := by
    apply invert (compact hg)
    intro X hX
    have hh := graph_add.mp ((graph_iff hg).mpr hX)
    have hp' := hφ _ _ hh
    rw [hB,map_sub,map_zero,map_smul,hp,smul_eq_mul,mul_one,zero_sub,neg_eq_zero] at hp'
    rw [hB,hp',zero_smul,sub_zero] at hh
    rw [hk X hh,hp',zero_smul]
  let S := solve (G hg) (V+B)
  have hs (X Y : E g) : Graph V X (Y-B X) ↔ X = S Y :=
    graph_add.symm.trans ((graph_iff hg).trans (solve_iff hu X Y))
  have hi (Y : E g) : φ (S Y) = φ Y := by
    have ht := hφ _ _ ((hs (S Y) Y).mpr rfl)
    rw [map_sub,hB,map_smul,hp,smul_eq_mul,mul_one,sub_eq_zero] at ht
    exact ht.symm
  have he' : S e = e := ((hs e e).mp (by rw [hB,hp,one_smul,sub_self];exact he)).symm
  refine ⟨S-B,by rw [sub_apply,he',hB,hp,one_smul,sub_self],
    fun Y => by rw [sub_apply,hB,map_sub,hi,map_smul,hp,smul_eq_mul,mul_one,sub_self],?_⟩
  intro X Y
  have hf := hs X (Y+B X)
  rw [add_sub_cancel_right,map_add,hB,map_smul,he',add_comm (S Y)] at hf
  constructor
  · intro ha
    have hh := hφ _ _ ha
    rw [sub_apply,hB,hh,zero_smul,sub_zero]
    exact ⟨rfl,hf.mp ha⟩
  rintro ⟨hh,ha⟩
  rw [sub_apply,hB,hh,zero_smul,sub_zero] at ha
  exact hf.mpr ha

end Spectral
end HeatSelection.Switch
