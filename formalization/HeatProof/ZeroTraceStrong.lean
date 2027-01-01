module

public import HeatProof.InitialSupport

/-!
# Strong regularity from time zero of a difference with vanishing trace
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}


theorem LinearHeat.zero_strong (hy : LinearHeat T 0 q y) (hg : Allowed g) :
    ∃ v l, Derivatives 0 T y v l ∧ ∀ᵐ r ∂dt 0 T, v r-l r = q r := by
  obtain ⟨z,v,l,⟨h₀,hv,he⟩,_⟩ := damped_solve hg (le_refl 0) hy.nonneg hy.forcing
  simp only [zero_smul,add_zero] at he
  have hz : LinearHeat T 0 q z := by
    refine ⟨hy.nonneg,hy.forcing,hv.primitive.continuous hy.nonneg,h₀,?_⟩
    intro s hs _
    refine ⟨v,l,hv.restrict hs.le le_rfl,?_⟩
    filter_upwards [ae_mono (dt_mono hs.le (le_refl T)) he] with r hr
    exact (sub_eq_iff_eq_add'.mp hr)
  have hh : EqOn y z (Icc 0 T) := fun _ hr => dist_le_zero.mp
    ((hy.nonexpansive hz hg hr).trans_eq (dist_self _))
  refine ⟨v,l,⟨hv.1,hv.2.1,?_,?_⟩,he⟩
  · intro t ht
    rw [hh ht,hh (left_mem_Icc.mpr hy.nonneg),hv.2.2.1 t ht]
  filter_upwards [dt_ae_closed 0 T,hv.2.2.2] with r hr hd
  rwa [hh hr]

end HeatSelection
