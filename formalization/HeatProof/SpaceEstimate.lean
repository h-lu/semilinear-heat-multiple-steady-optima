module

public import HeatProof.GraphLimit

/-!
# The spatial weighted inequality with the time derivative kept as a free H field
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

namespace Carleman

variable {φ ψ w f d a b k : Space g → ℝ} {α τ : ℝ} {x : Space g} {i : Fin g.n}

def W (g : Geometry) (α τ : ℝ) := times (weight_smooth g α τ).continuous
def K (g : Geometry) (α : ℝ) := times (slope_smooth g α).continuous
def D (g : Geometry) (α : ℝ) := times (speed_smooth g α).continuous
def V (g : Geometry) (α τ : ℝ) := times (coeffV_cont g α τ)
def A (hg : Allowed g) (α τ : ℝ) := lapOp hg (weight_smooth g α τ)

theorem W_ae (g : Geometry) (α τ : ℝ) : ActsAs (W g α τ) (weight α τ) :=
  times_ae _
theorem K_ae (g : Geometry) (α : ℝ) : ActsAs (K g α) (slopeK α) :=
  times_ae _
theorem D_ae (g : Geometry) (α : ℝ) : ActsAs (D g α) (speed α) :=
  times_ae _
theorem V_ae (g : Geometry) (α τ : ℝ) : ActsAs (V g α τ) (coeffV α τ) :=
  times_ae _

def output (g : Geometry) (α τ : ℝ) (Y v h : H g) :=
  W g α τ (v-h) + (3*τ) • K g α Y

theorem spatial_smooth (hg : Allowed g) (hα : 0 < α) (hτ : 0 ≤ τ)
    (hφ : ContDiff ℝ ∞ φ) (v : H g) :
    let u := wall g * φ
    let hu : ContDiff ℝ ∞ u := (wall_smooth g).mul hφ
    let y := field u hu.continuous
    let h := field (lap u) (lap_smooth hu).continuous
    let Y := W g α τ y
    τ*⟪Y,V g α τ Y⟫_ℝ - 2*⟪W g α τ v,A hg α τ h + τ^2 • D g α Y⟫_ℝ ≤
      ‖output g α τ Y v h‖^2 := by
  intro u hu y h Y
  let w := weight α τ * u
  have hw : ContDiff ℝ ∞ w := (weight_smooth g α τ).mul hu
  have hy : Y = field w hw.continuous := times_field _ _
  have hd : A hg α τ h = field (lap w) (lap_smooth hw).continuous :=
    lapOp_field hg _ hu (wall_dirichlet hg hφ)
  have hz : ∀ᵐ ξ ∂dx g, Y ξ = w ξ := by rw [hy];exact field_ae
  have hz' : ∀ᵐ ξ ∂dx g, A hg α τ h ξ = lap w ξ := by rw [hd];exact field_ae
  have hi := continuous_integrable_dx (cont_div (outflow_smooth α τ hw))
  have h₁ := (L2.integrable_inner (𝕜 := ℝ) Y (V g α τ Y)).const_mul τ
  have h₂ := (L2.integrable_inner (𝕜 := ℝ) (W g α τ v)
    (A hg α τ h + τ^2 • D g α Y)).const_mul 2
  have h₃ := norm_sq_integrable (Lp.memLp (output g α τ Y v h))
  have hm : ∀ᵐ ξ ∂dx g, τ*divF (outflow α τ w) ξ + τ*⟪Y ξ,V g α τ Y ξ⟫_ℝ -
      2*⟪W g α τ v ξ,(A hg α τ h + τ^2 • D g α Y) ξ⟫_ℝ ≤
        ‖output g α τ Y v h ξ‖^2 := by
    filter_upwards [hz,hz',W_ae g α τ v,V_ae g α τ Y,D_ae g α Y,K_ae g α Y,
      W_ae g α τ (v-h),Lp.coeFn_add (A hg α τ h) (τ^2 • D g α Y),
      Lp.coeFn_smul (τ^2) (D g α Y),Lp.coeFn_add (W g α τ (v-h)) ((3*τ) • K g α Y),
      Lp.coeFn_smul (3*τ) (K g α Y),Lp.coeFn_sub v h,
      field_ae (hf := (lap_smooth hu).continuous)] with ξ
      hy' hh hv hV hD hK hW h₄ h₅ h₆ h₇ h₈ h₉
    have h₀ : h ξ = lap u ξ := h₉
    simp only [output,Real.inner_apply,h₆,h₇,h₈,h₄,h₅,hW,hV,hK,hD,hv,hy',hh,h₀,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Real.norm_eq_abs,sq_abs]
    have he := carleman_point (x := ξ) hα hτ hu (v ξ)
    change τ*divF (outflow α τ w) ξ + τ*coeffV α τ ξ*(w ξ)^2 +
      2*(weight α τ ξ*v ξ)*symPart α τ w ξ ≤ _ at he
    unfold symPart at he
    linarith only [he]
  have hb := integral_mono_ae (((hi.const_mul τ).add h₁).sub h₂) h₃ hm
  rw [integral_sub' ((hi.const_mul τ).add h₁) h₂,integral_add' (hi.const_mul τ) h₁] at hb
  simp only [integral_const_mul,← L2.inner_def,← norm_sq_L2] at hb
  have hpos : 0 ≤ τ * ∫ ξ, divF (outflow α τ w) ξ ∂dx g := by
    have he : w = wall g * (weight α τ * φ) := mul_left_comm _ _ _
    rw [he]
    exact mul_nonneg hτ (integrated_flux hg hα _ (φ := weight α τ * φ) ((weight_smooth _ _ _).mul hφ))
  linarith only [hpos,hb]

end Carleman
end HeatSelection
