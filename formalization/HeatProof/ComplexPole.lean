module

public import HeatProof.ReducedShift

/-!
# A rank-one real splitting gives the required complex pole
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


variable {P : Problem g} {a p : H g} {e : E g} {φ : E g →L[ℝ] ℝ}

theorem simplePole (hg : Allowed g) (J : Linearized P a p)
    (he : Graph (frame hg J) e (r • e)) (hp : φ e = 1)
    (hk : ∀ X, Graph (frame hg J) X (r • X) → X = φ X • e)
    (hφ : ∀ X Y, Graph (frame hg J) X Y → φ Y = r*φ X) :
    SimplePole P a p (r:ℂ) := by
  let V := frame hg J-r • 1
  have hh : Graph V e 0 := graph_shift.mpr (by rwa [zero_add])
  obtain ⟨R,hR,hR',hs⟩ := reduced hg hh hp
    (fun X hx => hk X (by simpa only [zero_add] using graph_shift.mp hx))
    (fun X Y hx => by
      have h := hφ _ _ (graph_shift.mp hx)
      rwa [map_add,map_smul,smul_eq_mul,add_eq_right] at h)
  have hf : functional φ (pack e 0) = 1 := by
    apply Complex.ext <;> simp [hp]
  refine ⟨pack e 0,functional φ,cx R,fun h => one_ne_zero (by rw [← hf,h,map_zero]),hf,?_,?_,?_,?_⟩
  · rw [shift_iff hg J,shifted_real_iff,real_pack,imag_pack,map_zero,map_zero]
    exact ⟨hh,(graph_iff hg).mpr (by simp)⟩
  · apply ext <;> simp [hR]
  · intro y
    apply Complex.ext <;> simp [hR']
  intro x y
  rw [shift_iff hg J,shifted_real_iff]
  change (Graph V _ _ ∧ Graph V _ _) ↔ _
  rw [hs,hs]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    constructor
    · apply Complex.ext <;> simp [h₁,h₃]
    apply ext
    · simpa only [map_add,real_smul,real_pack,imag_pack,smul_zero,sub_zero,real_cx,
        functional_re] using h₂
    simpa only [map_add,imag_smul,real_pack,imag_pack,smul_zero,zero_add,imag_cx,
      functional_im] using h₄
  rintro ⟨ha,hb⟩
  have hr := congrArg realPart hb
  have hi := congrArg imagPart hb
  simp only [map_add,real_smul,imag_smul,real_pack,imag_pack,smul_zero,sub_zero,
    zero_add,real_cx,imag_cx,functional_im,functional_re] at hr hi
  exact ⟨⟨by rw [← functional_re,ha,Complex.zero_re],hr⟩,
    by rw [← functional_im,ha,Complex.zero_im],hi⟩

end Spectral
end HeatSelection.Switch
