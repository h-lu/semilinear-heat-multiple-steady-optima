module

public import HeatProof.FredholmLines

/-!
# Complexification of bounded maps and compactness of the Dirichlet inverse
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


theorem re_smul (z : ℂ) (x : HC g) : reField (z • x) =
    z.re • reField x - z.im • imField x := by
  apply Lp.ext
  filter_upwards [reField_ae (z • x),Lp.coeFn_smul z x,
    Lp.coeFn_sub (z.re • reField x) (z.im • imField x),
    Lp.coeFn_smul z.re (reField x),Lp.coeFn_smul z.im (imField x),
    reField_ae x,imField_ae x] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₃]
  simp only [h₁,h₂,Pi.sub_apply,Pi.smul_apply,h₄,h₅,h₆,h₇,smul_eq_mul]
  simp

theorem im_smul (z : ℂ) (x : HC g) : imField (z • x) =
    z.re • imField x + z.im • reField x := by
  apply Lp.ext
  filter_upwards [imField_ae (z • x),Lp.coeFn_smul z x,
    Lp.coeFn_add (z.re • imField x) (z.im • reField x),
    Lp.coeFn_smul z.re (imField x),Lp.coeFn_smul z.im (reField x),
    reField_ae x,imField_ae x] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₃]
  simp only [h₁,h₂,Pi.add_apply,Pi.smul_apply,h₄,h₅,h₆,h₇,smul_eq_mul]
  simp

theorem parts_ext {x y : HC g} (h : reField x = reField y) (h' : imField x = imField y) :
    x = y := by rw [← combine_parts x,h,h',combine_parts]

def cxMap (A : H g →L[ℝ] H g) : HC g →L[ℂ] HC g where
  toFun x := combine (A (reField x)) (A (imField x))
  map_add' x y := parts_ext (by simp) (by simp)
  map_smul' z x := parts_ext (by simp [re_smul]) (by simp [im_smul])
  cont := by unfold combine;fun_prop

@[simp] theorem re_cxMap (A : H g →L[ℝ] H g) (x : HC g) :
    reField (cxMap A x) = A (reField x) := combine_re _ _

@[simp] theorem im_cxMap (A : H g →L[ℝ] H g) (x : HC g) :
    imField (cxMap A x) = A (imField x) := combine_im _ _

theorem cx_compact {A : H g →L[ℝ] H g} (h : IsCompactOperator A) :
    IsCompactOperator (cxMap A) :=
  ((h.comp_clm reField).clm_comp ofField).add ((h.comp_clm imField).clm_comp iField)

abbrev CPair (g : Geometry) := HC g × HC g

def poissonPair (hg : Allowed g) : CPair g →L[ℂ] CPair g :=
  (cxMap (poisson hg)).prodMap (cxMap (poisson hg))

theorem poissonPair_compact (hg : Allowed g) : IsCompactOperator (poissonPair hg) := by
  have h := cx_compact (poisson_compact hg)
  let f := ContinuousLinearMap.fst ℂ (HC g) (HC g)
  let s := ContinuousLinearMap.snd ℂ (HC g) (HC g)
  let i := ContinuousLinearMap.inl ℂ (HC g) (HC g)
  let j := ContinuousLinearMap.inr ℂ (HC g) (HC g)
  have he : ⇑(poissonPair hg) = i ∘ (⇑(cxMap (poisson hg)) ∘ f) +
      j ∘ (⇑(cxMap (poisson hg)) ∘ s) := by
    funext x
    apply Prod.ext <;> simp [i,j,f,s,poissonPair]
  rw [he]
  exact ((h.comp_clm f).clm_comp i).add ((h.comp_clm s).clm_comp j)

end HeatSelection
