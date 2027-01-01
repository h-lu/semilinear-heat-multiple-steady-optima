module

public import HeatProof.SecondPairing

/-!
# The quadratic contribution of a periodic state deviation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T R M C B J K L ε δ ν : ℝ}
    {u v : U g} {V : Input g} {y z w p q h l F : Path g}
    {D : Linearized P a b} {hp : Model P}

theorem SteadyAdjoint.graph (hb : SteadyAdjoint P a b) (hp : Model P)
    (D : Linearized P a b) : Dirichlet b (D.Q b - sourceField hp a) := by
  obtain ⟨h,hd,he⟩ := hb
  have hh : h = D.Q b - sourceField hp a := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (D.Q b) (sourceField hp a),he,D.potential b,
      sourceField_ae hp a] with ξ h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₃,h₄]
    linarith only [h₂]
  rwa [← hh]

theorem Triple.increment (ht : Triple P a u b) (hp : Model P) (D : Linearized P a b)
    {H₀ G z A w : H g} (hz : Dirichlet a z) (he : inject hp.geometry u = A-z)
    (hx : Dirichlet x H₀) (hw : w-H₀+G = inject hp.geometry v) :
    2*(running P x v - m P + ⟪b,w⟫_ℝ) =
      ‖v-u‖^2 + 2*⟪b,D.Q (x-a)-(G-A)⟫_ℝ + P.β*‖observe g (x-a)‖^2 := by
  have h₁ := (ht.2.1.graph hp D).symm_inner (hx.sub hz)
  rw [inner_sub_left,D.potential.symm] at h₁
  have h₂ := inject_inner hp.geometry (v-u) b
  rw [real_inner_comm b (inject _ _),← neg_eq_iff_eq_neg.mpr (ht.feedback hp),inner_neg_right,
    real_inner_comm u (v-u),map_sub,← hw,he] at h₂
  simp only [inner_sub_right,inner_add_right] at h₂ ⊢
  rw [inner_sub_right] at h₁
  have h₃ := hp.running_change x a u v
  rw [((mem_optima_iff hp).mp ht.1).2,inner_sub_right] at h₃
  linarith only [h₁,h₂,h₃]

theorem weight_error (L : H g →L[ℝ] H g) {x y : H g} :
    ⟪x,L x⟫_ℝ - ⟪y,L y⟫_ℝ ≤ ‖L‖ * (‖x‖+‖y‖) * ‖x-y‖ := by
  have h₁ := (real_inner_le_norm x (L (x-y))).trans
    (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
  have h₂ := (real_inner_le_norm (x-y) (L y)).trans
    (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))
  rw [map_sub,inner_sub_right] at h₁
  rw [inner_sub_left] at h₂
  linarith only [h₁,h₂]

theorem weight_expansion (L : H g →L[ℝ] H g) {x y : H g}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hx : ‖x‖ ≤ B*ε) (he : ‖x-ε • y‖ ≤ K*ε^2) :
    ⟪x,L x⟫_ℝ ≤ ε^2*⟪y,L y⟫_ℝ + ‖L‖*(2*B+K)*K*ε^3 := by
  have hy : ‖ε • y‖ ≤ (B+K)*ε := by
    have h := norm_sub_le x (x-ε • y)
    rw [sub_sub_cancel] at h
    linarith only [hx,he,h,mul_le_mul_of_nonneg_left (pow_le_of_le_one hε hε'
      (show 2 ≠ (0:ℕ) by decide)) hK]
  have hh := (weight_error (x := x) (y := ε • y) L).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) (norm_nonneg _)) he (norm_nonneg _) (by positivity))
  rw [map_smul,real_inner_smul_right,real_inner_smul_left] at hh
  linarith only [hh]

end HeatSelection
