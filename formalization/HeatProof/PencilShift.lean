module

public import HeatProof.ComplexMap

/-!
# The exact complex pencil as a compact perturbation of the identity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {P : Problem g} {a b : H g} {hg : Allowed g} {D : Linearized P a b}

def toModes (X : CPair g) : Modes g :=
  ((reField X.1,imField X.1),(reField X.2,imField X.2))

def pencilBase (hg : Allowed g) (D : Linearized P a b) : CPair g →L[ℂ] CPair g :=
  let f := ContinuousLinearMap.fst ℂ (HC g) (HC g)
  let s := ContinuousLinearMap.snd ℂ (HC g) (HC g)
  ((-(cxMap D.Q).comp f - (cxMap (feedbackMap hg)).comp s)).prod
    ((cxMap D.M).comp f - (cxMap D.Q).comp s)

def pencilSpeed (g : Geometry) : CPair g →L[ℂ] CPair g :=
  (-(ContinuousLinearMap.fst ℂ (HC g) (HC g))).prod (ContinuousLinearMap.snd ℂ _ _)

theorem poisson_cx_iff (hg : Allowed g) (x f : HC g) :
    x = cxMap (poisson hg) f ↔
    Dirichlet (reField x) (-reField f) ∧ Dirichlet (imField x) (-imField f) := by
  rw [← poisson_iff hg,← poisson_iff hg,← re_cxMap,← im_cxMap]
  exact ⟨fun h => by rw [h];exact ⟨rfl,rfl⟩,fun h => parts_ext h.1.symm h.2.symm⟩

theorem pencil_cx_iff (hg : Allowed g) (D : Linearized P a b) (z : ℂ) (X : CPair g) :
    X = ((poissonPair hg).comp (pencilBase hg D)) X +
        z • ((poissonPair hg).comp (pencilSpeed g)) X ↔
      Pencil hg D z.re z.im 0 (toModes X) := by
  change X = poissonPair hg _ + z • poissonPair hg _ ↔ _
  rw [← map_smul,← map_add,Prod.ext_iff]
  change (_ = cxMap (poisson hg) _ ∧ _ = cxMap (poisson hg) _) ↔ _
  rw [poisson_cx_iff,poisson_cx_iff]
  simp [pencilBase,pencilSpeed,Pencil,toModes,diagonal,Harmonic,coupling,re_smul,im_smul]
  abel_nf

theorem toModes_zero (X : CPair g) : toModes X = 0 ↔ X = 0 := by
  simp only [toModes,Prod.mk_eq_zero]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact Prod.ext (parts_ext (by simp [h₁]) (by simp [h₂]))
      (parts_ext (by simp [h₃]) (by simp [h₄]))
  rintro rfl
  simp

theorem high_regular (hg : Allowed g) (D : Linearized P a b) :
    ∃ ν : ℝ, ∀ X : Modes g, Pencil hg D 0 ν 0 X → X = 0 := by
  obtain ⟨K,hK,h⟩ := pencil_compact hg D 0
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨L+1,fun X hx => ?_⟩
  by_contra hX
  have hh := hx.smul ‖X‖⁻¹
  rw [smul_zero] at hh
  have he := hL _ (h _ _ _ hh (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX)]) (by simp))
  rw [Real.norm_eq_abs] at he
  linarith only [he,le_abs_self (L+1)]

theorem shifted_regular (hg : Allowed g) (D : Linearized P a b) {μ : ℝ} (hμ : 0 < μ) :
    ∃ α : ℝ, 0 < α ∧ α < μ ∧ RegularLine hg D (-α) := by
  obtain ⟨ν,hν⟩ := high_regular hg D
  let z₀ : ℂ := ⟨0,ν⟩
  have hB : IsCompactOperator ((poissonPair hg).comp (pencilBase hg D)) :=
    (poissonPair_compact hg).comp_clm (pencilBase hg D)
  have hA : IsCompactOperator ((poissonPair hg).comp (pencilSpeed g)) :=
    (poissonPair_compact hg).comp_clm (pencilSpeed g)
  obtain ⟨α,hα,hα',h⟩ := affine_line (z₀ := z₀) hB hA
    (fun x he => (toModes_zero x).mp (hν _ ((pencil_cx_iff hg D z₀ x).mp he))) hμ
  refine ⟨α,hα,hα',?_⟩
  rintro η ⟨⟨x,y⟩,p,q⟩ hh
  let X : CPair g := (combine x y,combine p q)
  have he : toModes X = ((x,y),(p,q)) := by simp [toModes,X]
  rw [← he] at hh ⊢
  exact (toModes_zero X).mpr (h ⟨-α,η⟩ rfl X ((pencil_cx_iff hg D ⟨-α,η⟩ X).mpr hh))

end HeatSelection
