module

public import HeatProof.Mass

/-!
# An adjustable Nash inequality on the Dirichlet form domain
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


variable {φ : Space g → ℝ} {δ : ℝ} {x h : H g} {G : Gradient g}

theorem Test.nash (hφ : Test (domain g) φ) (hδ : 0 < δ) :
    ‖field φ hφ.1.continuous‖^2 ≤ 2*mass (field φ hφ.1.continuous)^2 /
      (shifts g δ).real univ + δ^2 * gradSize (firstPair φ hφ.1).2 ^ 2 := by
  let μ := shifts g δ
  let a := field φ hφ.1.continuous
  let b := field (localSum δ φ) (hφ.localSum_continuous δ)
  let C := gradSize (firstPair φ hφ.1).2
  have hc : 0 ≤ C := gradSize_nonneg _
  have hm : 0 < μ.real univ := shifts_pos g hδ
  have he : (∫ v, ∫ x, φ x * φ (x+v) ∂dx g ∂μ) = ⟪a,b⟫_ℝ := by
    rw [integral_integral_swap (hφ.correlation_integrable δ),field_inner_field]
    simp only [localSum,integral_const_mul]
  have hle : (∫ _ : Space g, ‖a‖^2 - δ * ‖a‖ * C ∂μ) ≤
      ∫ v, ∫ x, φ x * φ (x+v) ∂dx g ∂μ := by
    apply integral_mono_ae (integrable_const _) (hφ.correlation_integrable δ).integral_prod_left
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0:Space g))
      (ε := δ))] with v hv
    exact sub_le_comm.mp ((hφ.correlation_shift v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mem_ball_zero_iff.mp hv).le (norm_nonneg _)) hc))
  rw [he,integral_const,smul_eq_mul] at hle
  have hh := (le_div_iff₀' hm).mpr (hle.trans (hφ.average_mass δ))
  change ‖a‖^2 ≤ 2*mass a ^ 2 / μ.real univ + δ^2*C^2
  rw [mul_div_assoc]
  linarith only [hh,sq_nonneg (‖a‖-δ*C)]

theorem ZeroTrace.nash (hx : ZeroTrace x G) (hδ : 0 < δ) :
    ‖x‖^2 ≤ 2*mass x ^ 2 / (shifts g δ).real univ + δ^2*gradSize G^2 := by
  obtain ⟨_,φ,hφ,hx,hG⟩ := hx
  have h₁ := (field_limit fun k => (hφ k).1.continuous).mpr hx
  have h₂ : Tendsto (fun k => gradSize (firstPair (φ k) (hφ k).1).2)
      atTop (𝓝 (gradSize G)) :=
    tendsto_finsetSum _ fun i _ =>
      ((field_limit fun k => (smooth_partial (hφ k).1 i).continuous).mpr (hG i)).norm
  have h₃ := ((mass_continuous.tendsto x).comp h₁).pow 2
  exact le_of_tendsto_of_tendsto' (h₁.norm.pow 2)
    (((h₃.const_mul 2).div_const _).add ((h₂.pow 2).const_mul _))
    (fun n => (hφ n).nash hδ)

def unitVolume (g : Geometry) := (shifts g 1).real univ

theorem unitVolume_pos (g : Geometry) : 0 < unitVolume g := shifts_pos g one_pos

theorem shifts_lower (hg : Allowed g) (hδ : 0 < δ) (h : δ ≤ 1) :
    δ ^ 3 * unitVolume g ≤ (shifts g δ).real univ := by
  have he : (shifts g δ).real univ = δ ^ g.n * unitVolume g := by
    unfold unitVolume shifts
    simp only [measureReal_def,Measure.restrict_apply_univ]
    rw [Measure.addHaar_ball_of_pos volume _ hδ,finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ.le h hg.2.1) (unitVolume_pos g).le

theorem gradient_sq (hg : Allowed g) (G : Gradient g) :
    gradSize G ^ 2 ≤ 3 * ∑ i, ‖G i‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin g.n => (1:ℝ)) (fun i => ‖G i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg.2.1) (by positivity))

theorem Dirichlet.nash (hx : Dirichlet x h) (hg : Allowed g) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ‖x‖^2 ≤ 2*mass x ^ 2 / (δ ^ 3 * unitVolume g) + 3*δ^2*(-⟪x,h⟫_ℝ) := by
  obtain ⟨G,D,hG,hD,rfl⟩ := hx
  apply (hG.nash hδ).trans
  rw [green hG hD,neg_neg]
  simp only [real_inner_self_eq_norm_sq]
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by positivity) (unitVolume_pos g)) (shifts_lower hg hδ hd)
  · linarith only [mul_le_mul_of_nonneg_left (gradient_sq hg G) (sq_nonneg δ)]

end HeatSelection
