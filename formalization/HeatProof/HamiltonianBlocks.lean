module

public import HeatProof.PhaseResolvent

/-!
# Bounded blocks of the real and complex Hamiltonian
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


def blocks (hg : Allowed g) (Q M : Op g) : Mat g :=
  let f := ContinuousLinearMap.fst ℝ (H g) (H g)
  let s := ContinuousLinearMap.snd ℝ (H g) (H g)
  ((inside hg).comp s - Q.comp f).prod (M.comp f + Q.comp s)

theorem blocks_apply (hg : Allowed g) (Q M : Op g) (X : E g) :
    blocks hg Q M X = (inside hg X.2 - Q X.1, M X.1 + Q X.2) := rfl

theorem blocks_cont (hg : Allowed g) :
    Continuous (fun p : Op g × Op g => blocks hg p.1 p.2) := by
  let i := ContinuousLinearMap.inl ℝ (H g) (H g)
  let j := ContinuousLinearMap.inr ℝ (H g) (H g)
  let f := ContinuousLinearMap.fst ℝ (H g) (H g)
  let s := ContinuousLinearMap.snd ℝ (H g) (H g)
  have he (Q M : Op g) : blocks hg Q M =
      i.comp ((inside hg).comp s-Q.comp f) + j.comp (M.comp f+Q.comp s) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [blocks_apply,i,j,f,s]
  simp_rw [he]
  fun_prop

variable {P : Problem g} {a p : H g}
def frame (hg : Allowed g) (J : Linearized P a p) := blocks hg J.Q J.M

theorem cx_blocks (hg : Allowed g) (Q M : Op g) (x : Phase g) :
    cx (blocks hg Q M) x =
      (cxMap (inside hg) x.2 - cxMap Q x.1, cxMap M x.1 + cxMap Q x.2) := by
  apply ext
  · rw [real_cx,blocks_apply]
    simp [realPart]
  rw [imag_cx,blocks_apply]
  simp [imagPart]

theorem cx_acts {Q : Op g} {f : Space g → ℝ} (h : ActsAs Q f) (x : HC g) :
    ∀ᵐ ξ ∂dx g, cxMap Q x ξ = f ξ * x ξ := by
  filter_upwards [reField_ae (cxMap Q x),imField_ae (cxMap Q x),
    h (reField x),h (imField x),reField_ae x,imField_ae x] with ξ hr hi hx hy h₁ h₂
  rw [re_cxMap,hx,h₁] at hr
  rw [im_cxMap,hy,h₂] at hi
  apply Complex.ext <;> simp [← hr,← hi]

theorem cx_inside (hg : Allowed g) (x : HC g) :
    ∀ᵐ ξ ∂dx g, cxMap (inside hg) x ξ = (actuator g).indicator (fun q => x q) ξ := by
  filter_upwards [cx_acts (inside_ae hg) x] with ξ h
  by_cases he : ξ ∈ actuator g <;> simp [h,he]

theorem frame_ae (hg : Allowed g) (J : Linearized P a p) (x : Phase g) :
    ∀ᵐ ξ ∂dx g, (cx (frame hg J) x).1 ξ =
        (actuator g).indicator (fun q => x.2 q) ξ - deriv P.f (a ξ) * x.1 ξ ∧
      (cx (frame hg J) x).2 ξ =
        multiplier P a p ξ * x.1 ξ + deriv P.f (a ξ) * x.2 ξ := by
  rw [frame,cx_blocks]
  filter_upwards [cx_inside hg x.2,cx_acts J.potential x.1,cx_acts J.potential x.2,
    cx_acts J.weight x.1,Lp.coeFn_sub (cxMap (inside hg) x.2) (cxMap J.Q x.1),
    Lp.coeFn_add (cxMap J.M x.1) (cxMap J.Q x.2)] with ξ hi hx hy hm hs ha
  simp only [hs,ha,Pi.add_apply,Pi.sub_apply,hi,hx,hy,hm,and_self]

end Spectral
end HeatSelection.Switch
