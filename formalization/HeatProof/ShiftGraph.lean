module

public import HeatProof.HamiltonianBlocks

/-!
# Exact agreement with the reviewed two-component complex shift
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


variable {P : Problem g} {a p : H g} {s : ℂ} {x y : Phase g}

theorem shift_iff (hg : Allowed g) (J : Linearized P a p) :
    Shift P a p s x y ↔ Shifted (frame hg J) s x y := by
  rw [shifted_dirichlet]
  let V := cx (frame hg J) x
  let l := (y+s • x).1-V.1
  let k := V.2-(y+s • x).2
  have he : ∀ᵐ ξ ∂dx g,
      y.1 ξ = l ξ - deriv P.f (a ξ) * x.1 ξ +
        (actuator g).indicator (fun q => x.2 q) ξ - s*x.1 ξ ∧
      y.2 ξ = multiplier P a p ξ * x.1 ξ - k ξ + deriv P.f (a ξ) * x.2 ξ - s*x.2 ξ := by
    filter_upwards [frame_ae hg J x,Lp.coeFn_sub (y.1+s • x.1) V.1,
      Lp.coeFn_sub V.2 (y.2+s • x.2),Lp.coeFn_add y.1 (s • x.1),
      Lp.coeFn_add y.2 (s • x.2),Lp.coeFn_smul s x.1,Lp.coeFn_smul s x.2]
      with ξ hv h₁ h₂ h₃ h₄ h₅ h₆
    change V.1 ξ = _ ∧ V.2 ξ = _ at hv
    simp only [l,k,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,h₁,h₂,
      Pi.sub_apply,h₃,h₄,Pi.add_apply,h₅,h₆,Pi.smul_apply,smul_eq_mul,hv.1,hv.2]
    constructor <;> ring
  refine ⟨?_,fun h => ⟨_,_,h.1,h.2,he⟩⟩
  rintro ⟨l',k',hl,hk,h⟩
  have hl' : l' = l := by
    apply Lp.ext
    filter_upwards [h,he] with ξ h h'
    exact sub_left_inj.mp (add_right_cancel (sub_left_inj.mp (h.1.symm.trans h'.1)))
  have hk' : k' = k := by
    apply Lp.ext
    filter_upwards [h,he] with ξ h h'
    exact sub_right_inj.mp (add_right_cancel (sub_left_inj.mp (h.2.symm.trans h'.2)))
  rw [hl'] at hl
  rw [hk'] at hk
  exact ⟨hl,hk⟩

theorem regular (hg : Allowed g) (J : Linearized P a p)
    (hi : ∀ X Y, EigenPair (frame hg J) s.re s.im X Y → X = 0 ∧ Y = 0) :
    Regular P a p s := by
  obtain ⟨R,hR⟩ := shifted_regular_of_kernel hg (s := s) (V := frame hg J) (by
    intro x hx
    obtain ⟨hx,hy⟩ := hi _ _ (kernel_iff.mp hx)
    exact ext (by rwa [map_zero]) (by rwa [map_zero]))
  exact ⟨R,fun _ _ => (shift_iff hg J).trans (hR _ _)⟩

end Spectral
end HeatSelection.Switch
