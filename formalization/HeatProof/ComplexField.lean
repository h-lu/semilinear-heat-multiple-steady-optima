module

public import HeatProof.ComplexTrace

/-!
# Real coordinates on the complex state and actuator Hilbert spaces
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Fields
variable {α : Type} [MeasurableSpace α] {μ : Measure α}

def reField : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.reCLM.compLpL 2 μ
def imField : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.imCLM.compLpL 2 μ
def ofField : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ
def iField : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := (Complex.I • Complex.ofRealCLM).compLpL 2 μ
def combine (x y : Lp ℝ 2 μ) : Lp ℂ 2 μ := ofField x + iField y

theorem reField_ae (x : Lp ℂ 2 μ) : ∀ᵐ ξ ∂μ, reField x ξ = (x ξ).re :=
  Complex.reCLM.coeFn_compLpL _
theorem imField_ae (x : Lp ℂ 2 μ) : ∀ᵐ ξ ∂μ, imField x ξ = (x ξ).im :=
  Complex.imCLM.coeFn_compLpL _
theorem ofField_ae (x : Lp ℝ 2 μ) : ∀ᵐ ξ ∂μ, ofField x ξ = (x ξ : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL _
theorem iField_ae (x : Lp ℝ 2 μ) : ∀ᵐ ξ ∂μ, iField x ξ = Complex.I * (x ξ : ℂ) :=
  (Complex.I • Complex.ofRealCLM).coeFn_compLpL _

theorem combine_ae (x y : Lp ℝ 2 μ) :
    ∀ᵐ ξ ∂μ, combine x y ξ = (x ξ : ℂ) + Complex.I * y ξ :=
  by
    filter_upwards [Lp.coeFn_add (ofField x) (iField y),ofField_ae x,iField_ae y] with ξ h₁ h₂ h₃
    rw [combine,h₁,Pi.add_apply,h₂,h₃]

@[simp] theorem combine_re (x y : Lp ℝ 2 μ) : reField (combine x y) = x := by
  apply Lp.ext
  filter_upwards [reField_ae (combine x y),combine_ae x y] with ξ h₁ h₂
  simp [h₁,h₂]
@[simp] theorem combine_im (x y : Lp ℝ 2 μ) : imField (combine x y) = y := by
  apply Lp.ext
  filter_upwards [imField_ae (combine x y),combine_ae x y] with ξ h₁ h₂
  simp [h₁,h₂]
@[simp] theorem combine_parts (x : Lp ℂ 2 μ) : combine (reField x) (imField x) = x := by
  apply Lp.ext
  filter_upwards [combine_ae (reField x) (imField x),reField_ae x,imField_ae x] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_comm,Complex.re_add_im]

theorem combine_norm_ae (x y : Lp ℝ 2 μ) :
    ∀ᵐ ξ ∂μ, ‖combine x y ξ‖^2 = ‖x ξ‖^2 + ‖y ξ‖^2 := by
  filter_upwards [combine_ae x y] with ξ h
  rw [Complex.sq_norm,Complex.normSq_apply,h]
  simp [sq,Real.norm_eq_abs]

theorem combine_norm (x y : Lp ℝ 2 μ) : ‖combine x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_sq_L2,norm_sq_L2 x,norm_sq_L2 y,← integral_add
    (norm_sq_integrable (Lp.memLp x)) (norm_sq_integrable (Lp.memLp y))]
  exact integral_congr_ae (combine_norm_ae x y)

@[simp] theorem ofField_norm (x : Lp ℝ 2 μ) : ‖ofField x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [combine] using combine_norm x 0

end Fields

theorem Dirichlet.combine {a b h l : H g} (ha : Dirichlet a h) (hb : Dirichlet b l) :
    Dirichlet (combine a b) (combine h l) :=
  (ha.map Complex.ofRealCLM).plus (hb.map (Complex.I • Complex.ofRealCLM))

theorem Dirichlet.re {x y : HC g} (hx : Dirichlet x y) : Dirichlet (reField x) (reField y) :=
  hx.map Complex.reCLM

theorem Dirichlet.im {x y : HC g} (hx : Dirichlet x y) : Dirichlet (imField x) (imField y) :=
  hx.map Complex.imCLM

end HeatSelection
