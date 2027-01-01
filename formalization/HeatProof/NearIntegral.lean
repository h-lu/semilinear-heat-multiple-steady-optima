module

public import HeatProof.NearResidual

/-!
# The integrated error on a fixed window and relative error on the suffix
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T r μ η C δ R S K B L : ℝ}
    {y z p v q h l : Path g} {u : Input g} {w : Representative g} {c : U g}
    {D : Linearized P a b} {hp : Model P}
variable {N A J d ε τ U : ℝ} {F : Path g} {V : Input g}

variable {α κ : ℝ} {X Y G : Path g} {hg : Allowed g}

theorem forcedResidual.suffix (hr : forcedResidual hg D κ T y p v q h l G)
    (hL : 0 ≤ L) (he : ∀ᵐ t ∂dt L T, G t = 0) (hκ : 0 ≤ κ) (hm : κ ≤ μ) :
    smallResidual hg D 0 μ L T y p v q h l := by
  filter_upwards [ae_mono (dt_mono hL le_rfl) hr,he] with r h₁ h₂
  rw [h₂,sub_zero] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hm _) (pairSq_nonneg _ _))

theorem forcedResidual.approx (hr : forcedResidual hg D κ T y p v q h l G)
    (hx : Derivatives 0 T y v h) (hp : Derivatives 0 T p q l)
    (hU : 0 ≤ U) (hT : U ≤ T) (hα : 0 ≤ α)
    (hb : ∀ r ∈ Icc 0 T, expPair α r (y r) (p r) ≤ 1)
    (hG : MemLp G 2 (dt 0 U)) (he : (∫ t, ‖G t‖^2 ∂dt 0 U) ≤ C)
    (hδ : 2*κ^2*U+2*C ≤ δ) : ApproxMotion hg D U δ y p v q h l := by
  have ha := hx.restrict le_rfl hT
  have hb' := hp.restrict le_rfl hT
  obtain ⟨hf,hg'⟩ := residual_mem hg D 0 ha hb' hU
  have hm := (norm_sq_integrable hG).const_mul 2
  refine ⟨ha,hb',?_⟩
  calc
    _ ≤ ∫ t, 2*κ^2+2*‖G t‖^2 ∂dt 0 U := by
      refine integral_mono_ae ((norm_sq_integrable hf).add (norm_sq_integrable hg'))
        ((integrable_const (2*κ^2)).add hm) ?_
      apply ae_mono (dt_mono le_rfl hT)
      filter_upwards [hr,dt_ae_closed 0 T] with t ht ht'
      let f := forwardR hg D 0 (y t) (p t) (v t) (h t)
      let g' := backwardR D 0 (y t) (p t) (q t) (l t)
      have h₁ := ht.trans (mul_le_of_le_one_right (sq_nonneg _)
        (expPair_le hα ht'.1 (hb _ ht')))
      have h₂ := add_norm_sq (f-G t) (G t)
      rw [sub_add_cancel] at h₂
      change ‖f-G t‖^2+‖g'‖^2 ≤ κ^2 at h₁
      change ‖f‖^2+‖g'‖^2 ≤ 2*κ^2+2*‖G t‖^2
      linarith only [h₁,h₂,sq_nonneg ‖g'‖]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hm,integral_const,dt_univ hU,
        sub_zero,smul_eq_mul,integral_const_mul]
      linarith only [he,hδ]

theorem NearSystem.control_error (hm : NearSystem hp L T u y p S C)
    (hU : U ≤ T) (d : ℝ) :
    let G := d • force hp.geometry (controlGradient hp.geometry u p)
    MemLp G 2 (dt 0 U) ∧ (∫ t, ‖G t‖^2 ∂dt 0 U) ≤ d^2*C ∧
      (∀ᵐ t ∂dt L U, G t = 0) := by
  have hf := gradient_mem hp.geometry hm.input hm.adj.1
  refine ⟨((force_mem hp.geometry hf).const_smul d).mono_measure (dt_mono le_rfl hU),?_,?_⟩
  · simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,force,LinearIsometry.norm_map,
      mul_pow,sq_abs,integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_mono_measure (dt_mono le_rfl hU)
      (Eventually.of_forall fun _ => sq_nonneg _) (norm_sq_integrable hf)).trans
      hm.estimate) (sq_nonneg _)
  filter_upwards [ae_mono (dt_mono le_rfl hU) hm.exact_tail] with r h
  simp only [Pi.smul_apply,force,h,map_zero,smul_zero]

end HeatSelection
