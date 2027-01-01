module

public import HeatProof.BoundedPotential
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Exterior tracking, its first variation and the actual linearized coefficient
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}

def sourceField (hp : Model P) (x : H g) : H g :=
  P.β • liftObs g (observe g x - target hp)

theorem sourceField_cont (hp : Model P) : Continuous (sourceField hp) :=
  (continuous_const (y := P.β)).smul ((liftObs g).continuous.comp
    ((observe g).continuous.sub (continuous_const (y := target hp))))

theorem sourceField_ae (hp : Model P) (x : H g) :
    ⇑(sourceField hp x) =ᵐ[dx g] source P x := by
  have he : ⇑(observe g x - target hp) =ᵐ[(dx g).restrict (exterior g)] residual P x := by
    rw [exterior_restrict]
    exact res_ae hp x
  rw [EventuallyEq,ae_restrict_iff' (exterior_measurable g)] at he
  refine (Lp.coeFn_smul P.β (liftObs g (observe g x - target hp))).trans ?_
  filter_upwards [he,liftObs_ae (observe g x-target hp)] with ξ h h'
  by_cases hx : ξ ∈ exterior g
  · simp only [Pi.smul_apply,smul_eq_mul,h',source,indicator_of_mem hx,h hx]
  simp only [Pi.smul_apply,smul_eq_mul,h',source,indicator_of_notMem hx]

theorem Model.source_bound (hp : Model P) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : H g, BoundedBy x R → BoundedBy (sourceField hp x) A := by
  let Z := lpNorm P.z ∞ (dz g)
  have hZ : 0 ≤ Z := lpNorm_nonneg
  have ha : 0 ≤ P.β * (|R|+Z) := mul_nonneg hp.beta_pos.le (add_nonneg (abs_nonneg _) hZ)
  refine ⟨_,ha,fun x hx => ?_⟩
  have hz : ∀ᵐ ξ ∂(dx g).restrict (exterior g), |P.z ξ| ≤ Z := by
    rw [exterior_restrict]
    exact ae_le_lpNorm_exponent_top hp.bounded
  rw [ae_restrict_iff' (exterior_measurable g)] at hz
  filter_upwards [hx,hz,sourceField_ae hp x] with ξ h₁ h₂ h₃
  rw [h₃,source]
  by_cases hi : ξ ∈ exterior g
  · rw [indicator_of_mem hi,abs_mul,abs_of_pos hp.beta_pos]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (h₁.trans (le_abs_self R)) (h₂ hi))) hp.beta_pos.le
  rwa [indicator_of_notMem hi,mul_zero,abs_zero]

theorem Model.source_variation (hp : Model P) (x c : H g) (u : U g) :
    running P x u - running P c u =
      ⟪sourceField hp c,x-c⟫_ℝ + P.β/2 * ‖observe g (x-c)‖^2 := by
  rw [hp.running_eq,hp.running_eq,sourceField,real_inner_smul_left,liftObs_inner,
    show observe g x - target hp = (observe g c - target hp) + observe g (x-c) by
      rw [map_sub];abel,norm_add_sq_real]
  ring

theorem Model.coefficient (hp : Model P) (R : ℝ) :
    ∃ (K : ℝ) (Q : Coefficient K), ∀ r : ℝ, |r| ≤ R → Q.val r = deriv P.f r := by
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have hc := hp.smooth.continuous_deriv (by norm_num)
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_le_self (Nat.cast_nonneg n))) hc.continuousOn
  refine ⟨deriv P.f r,⟨deriv P.f ∘ clip n,hc.comp (clip_lipschitz n).continuous,
    fun s => ⟨hp.mono.deriv_nonneg,hr (clip_mem n s)⟩⟩,fun s hs => ?_⟩
  have hh := abs_le.mp (hs.trans hn.le)
  simp only [Function.comp_apply,clip,max_eq_left hh.1,min_eq_left hh.2]

end HeatSelection
