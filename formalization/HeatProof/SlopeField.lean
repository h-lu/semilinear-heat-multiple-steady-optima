module

public import HeatProof.TiedWell

/-!
# Bounded multiplication and the slope fields in the shifted equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


theorem slope_le (x : ℝ) : |slope x| ≤ |x| := by
  rw [slope,abs_div,abs_of_pos (root_pos _)]
  exact div_le_self (abs_nonneg _) (root_ge _)

theorem slope_lip : LipschitzWith 1 slope := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (slope_deriv x).differentiableAt)
  intro x
  rw [(slope_deriv x).deriv]
  have h : ‖bend x‖ ≤ 1 := by
    have hr := root_pos x
    rw [bend,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (one_le_pow₀ (root_ge _))
  exact_mod_cast h

def Slope (x : H g) : H g := slope_lip.compLp slope_zero x

theorem Slope_ae (x : H g) : ∀ᵐ ξ ∂dx g, Slope x ξ = slope (x ξ) :=
  slope_lip.coeFn_compLp slope_zero x

theorem Slope_norm (x : H g) : ‖Slope x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Slope_ae x] with ξ he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he]
  exact slope_le _

theorem slope_defect (x : ℝ) : |slope x - x| ≤ shape x := by
  have h : slope x - x = -(slope x * shape x) := by
    rw [slope,shape]
    have hr := root_pos x
    field_simp
    ring
  rw [h,abs_neg,abs_mul,abs_of_nonneg (shape_nonneg _)]
  exact mul_le_of_le_one_left (shape_nonneg _) (slope_bound _)

theorem defect_norm (x : H g) : ‖Slope x-x‖ ≤ ‖Shape x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Slope_ae x,Shape_ae x,Lp.coeFn_sub (Slope x) x] with ξ hs hh he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he,Pi.sub_apply,hs,hh,abs_of_nonneg (shape_nonneg _)]
  exact slope_defect _

def multSlope (x : H g) :=
  (multiply_exists (b := fun ξ => slope (x ξ)) (K := 1)
    (slope_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x))
    (Eventually.of_forall fun _ => slope_bound _)).choose

theorem multSlope_ae (x : H g) : ActsAs (multSlope x) (fun ξ => slope (x ξ)) :=
  (multiply_exists (b := fun ξ => slope (x ξ)) (K := 1)
    (slope_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x))
    (Eventually.of_forall fun _ => slope_bound _)).choose_spec

theorem multSlope_norm (x y : H g) : ‖multSlope x y‖ ≤ ‖y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [multSlope_ae x y] with ξ he
  rw [he,norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (slope_bound _)

def outside (g : Geometry) : H g →L[ℝ] H g := (liftObs g).toContinuousLinearMap.comp (observe g)

theorem outside_ae (g : Geometry) :
    ActsAs (outside g) ((exterior g).indicator (fun _ => 1)) := by
  intro x
  have he : ⇑(observe g x) =ᵐ[(dx g).restrict (exterior g)] x := by
    rw [exterior_restrict]; exact observe_ae _
  rw [EventuallyEq,ae_restrict_iff' (exterior_measurable g)] at he
  filter_upwards [he,liftObs_ae (observe g x)] with ξ ha hb
  change liftObs g (observe g x) ξ = _
  rw [hb]
  by_cases hi : ξ ∈ exterior g
  · rw [indicator_of_mem hi,ha hi,indicator_of_mem hi,one_mul]
  rw [indicator_of_notMem hi,indicator_of_notMem hi,zero_mul]

theorem outside_norm (x : H g) : ‖outside g x‖ ≤ ‖x‖ :=
  ((liftObs g).norm_map _).le.trans (observe_le x)

theorem outside_inner (x : H g) : ⟪x,outside g x⟫_ℝ = ‖observe g x‖^2 := by
  change ⟪x,liftObs g (observe g x)⟫_ℝ = _
  rw [real_inner_comm,liftObs_inner,real_inner_self_eq_norm_sq]

end HeatSelection.Switch
