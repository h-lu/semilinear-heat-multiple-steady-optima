module

public import HeatProof.PhaseGraph

/-!
# Complexification of the two-component spatial space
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


def realPart : Phase g →L[ℝ] E g := reField.prodMap reField
def imagPart : Phase g →L[ℝ] E g := imField.prodMap imField

def pack (X Y : E g) : Phase g := (combine X.1 Y.1,combine X.2 Y.2)

@[simp] theorem real_pack (X Y : E g) : realPart (pack X Y) = X := by
  simp [realPart,pack]

@[simp] theorem imag_pack (X Y : E g) : imagPart (pack X Y) = Y := by
  simp [imagPart,pack]

@[simp] theorem pack_parts (x : Phase g) : pack (realPart x) (imagPart x) = x := by
  simp [pack,realPart,imagPart]

theorem ext {x y : Phase g} (he : realPart x = realPart y)
    (hi : imagPart x = imagPart y) : x = y := by
  rw [← pack_parts x,he,hi,pack_parts]

theorem real_smul (s : ℂ) (x : Phase g) :
    realPart (s • x) = s.re • realPart x - s.im • imagPart x := by
  apply Prod.ext <;> simp [realPart,imagPart,re_smul]

theorem imag_smul (s : ℂ) (x : Phase g) :
    imagPart (s • x) = s.re • imagPart x + s.im • realPart x := by
  apply Prod.ext <;> simp [realPart,imagPart,im_smul]

def cx (V : Mat g) : CMat g where
  toFun x := pack (V (realPart x)) (V (imagPart x))
  map_add' x y := ext (by simp) (by simp)
  map_smul' s x := ext (by simp [real_smul]) (by simp [imag_smul])
  cont := by unfold pack combine; fun_prop

@[simp] theorem real_cx (V : Mat g) (x : Phase g) :
    realPart (cx V x) = V (realPart x) := real_pack _ _

@[simp] theorem imag_cx (V : Mat g) (x : Phase g) :
    imagPart (cx V x) = V (imagPart x) := imag_pack _ _

def functional (φ : E g →L[ℝ] ℝ) : Phase g →L[ℂ] ℂ where
  toFun X := (φ (realPart X) : ℂ) + Complex.I * (φ (imagPart X) : ℂ)
  map_add' x y := by simp; ring
  map_smul' s x := by
    apply Complex.ext <;> simp [real_smul,imag_smul]
  cont := by fun_prop

@[simp] theorem functional_re (φ : E g →L[ℝ] ℝ) (x : Phase g) :
    (functional φ x).re = φ (realPart x) := by
  change ((φ (realPart x) : ℂ) + Complex.I * _).re = _
  simp

@[simp] theorem functional_im (φ : E g →L[ℝ] ℝ) (x : Phase g) :
    (functional φ x).im = φ (imagPart x) := by
  change ((φ (realPart x) : ℂ) + Complex.I * _).im = _
  simp

theorem cx_compact_of {V : Mat g} (hp : IsCompactOperator V) : IsCompactOperator (cx V) := by
  let i : E g →L[ℝ] Phase g := ofField.prodMap ofField
  let j : E g →L[ℝ] Phase g := iField.prodMap iField
  have he : ⇑(cx V) = i ∘ (⇑V ∘ realPart) + j ∘ (⇑V ∘ imagPart) := by
    funext x
    rfl
  rw [he]
  exact ((hp.comp_clm realPart).clm_comp i).add ((hp.comp_clm imagPart).clm_comp j)

end Spectral
end HeatSelection.Switch
