module

public import HeatProof.Increments

/-!
# Spatial absolute values, the L¹ norm and local averages
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section Absolute

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

def magnitude (x : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  lipschitzWith_one_norm.compLp (norm_zero (E := ℝ)) x

theorem magnitude_ae (x : Lp ℝ 2 μ) :
    ⇑(magnitude x) =ᵐ[μ] fun ξ => |x ξ| :=
  lipschitzWith_one_norm.coeFn_compLp _ x

theorem magnitude_continuous : Continuous (magnitude (μ := μ)) :=
  lipschitzWith_one_norm.continuous_compLp norm_zero

@[simp] theorem magnitude_norm (x : Lp ℝ 2 μ) : ‖magnitude x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_L2,norm_sq_L2]
  apply integral_congr_ae
  filter_upwards [magnitude_ae x] with ξ hξ
  simp [hξ]

end Absolute

def mass (x : H g) : ℝ := ∫ ξ, |x ξ| ∂dx g

def ones (g : Geometry) : H g := field (fun _ => 1) continuous_const

theorem ones_ae : ⇑(ones g) =ᵐ[dx g] (fun _ => 1) := field_ae

theorem mass_nonneg (x : H g) : 0 ≤ mass x := integral_nonneg fun _ => abs_nonneg _

theorem mass_eq (x : H g) : mass x = ⟪ones g,magnitude x⟫_ℝ := by
  rw [ones,field_inner]
  simp only [one_smul]
  exact integral_congr_ae (magnitude_ae _).symm

theorem mass_continuous : Continuous (mass (g := g)) := by
  rw [show mass (g := g) = fun x => ⟪ones g,magnitude x⟫_ℝ from funext mass_eq]
  exact continuous_const.inner magnitude_continuous

theorem mass_field {φ : Space g → ℝ} (hφ : Continuous φ) :
    mass (field φ hφ) = ∫ ξ, |φ ξ| ∂dx g :=
  integral_congr_ae (field_ae.fun_comp abs)

theorem ballWeight_mass (x : H g) (ξ : Space g) (δ : ℝ) :
    |⟪x,ballWeight ξ δ⟫_ℝ| ≤ mass x := by
  rw [L2.inner_def]
  apply abs_integral_le_integral_abs.trans
  have hi : Integrable (fun z => |x z|) (dx g) :=
    ((Lp.memLp x).integrable (by norm_num)).abs
  refine integral_mono_ae (L2.integrable_inner _ _).abs hi ?_
  filter_upwards [(ballWeight_mem ξ δ).coeFn_toLp] with z hz
  rw [Real.inner_apply,ballWeight,hz]
  by_cases h : z ∈ Metric.ball ξ δ <;> simp [h]

theorem Test.average_mass {φ : Space g → ℝ} (hφ : Test (domain g) φ) (δ : ℝ) :
    ⟪field φ hφ.1.continuous,field (localSum δ φ) (hφ.localSum_continuous δ)⟫_ℝ ≤
      mass (field φ hφ.1.continuous) ^ 2 := by
  let x := field φ hφ.1.continuous
  let y := field (localSum δ φ) (hφ.localSum_continuous δ)
  have h : (∫ z, |x z| * mass x ∂dx g) = mass x ^ 2 := by
    rw [integral_mul_const,sq];rfl
  change ⟪x,y⟫_ℝ ≤ mass x ^ 2
  rw [L2.inner_def,← h]
  refine integral_mono_ae (L2.integrable_inner _ _)
    (((Lp.memLp x).integrable (by norm_num)).abs.mul_const _) ?_
  filter_upwards [field_ae (hf := hφ.localSum_continuous δ)] with ξ hξ
  apply (le_abs_self _).trans
  rw [Real.inner_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (show |y ξ| ≤ mass x by rw [show y ξ = localSum δ φ ξ from hξ,hφ.localSum_inner];exact ballWeight_mass _ _ _)
    (abs_nonneg _)

end HeatSelection
