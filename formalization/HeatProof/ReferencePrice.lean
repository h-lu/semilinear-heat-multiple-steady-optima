module

public import HeatProof.Annulus

/-!
# The reference costate and its multiplier at the zero well
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


def basePrice (hN : Test (annulus g) N) (ε Λ : ℝ) : H g := (Λ/ε) • bump hN

variable (hN : Test (annulus g) N)

theorem base_ae (ε Λ : ℝ) :
    ∀ᵐ x ∂dx g, basePrice hN ε Λ x = (Λ/ε)*N x := by
  filter_upwards [Lp.coeFn_smul (Λ/ε) (bump hN),bump_eq hN] with x he hn
  rw [basePrice,he,Pi.smul_apply,hn,smul_eq_mul]

theorem base_input (hg : Allowed g) (ε Λ : ℝ) :
    cut (du_le_dx hg) (basePrice hN ε Λ) = 0 := by
  rw [basePrice,map_smul,bump_input hN hg,smul_zero]

theorem base_adjoint (he : 0 < ε) (hb : 0 < β) (Λ : ℝ) :
    SteadyAdjoint (family g N ε β Λ) 0 (basePrice hN ε Λ) := by
  refine ⟨_,(bump_graph hN).smul (Λ/ε),?_⟩
  filter_upwards [base_ae hN ε Λ,lapBump_eq hN,Lp.coeFn_smul (Λ/ε) (lapBump hN),
    Lp.coeFn_zero ℝ 2 (dx g)] with x h₁ h₂ h₃ h₀
  rw [h₁,h₃,Pi.smul_apply,smul_eq_mul,h₂,h₀,Pi.zero_apply,reaction_deriv,slope_zero,source]
  by_cases hx : x ∈ exterior g
  · rw [indicator_of_mem hx,residual,h₀,Pi.zero_apply]
    simp only [family]
    field_simp
    ring
  · obtain ⟨hz,hl⟩ := off_exterior hN hx
    rw [indicator_of_notMem hx,hz,hl]
    ring

theorem zero_multiplier (he : 0 < ε) (β Λ : ℝ) :
    ∀ᵐ x ∂dx g, multiplier (family g N ε β Λ) 0 (basePrice hN ε Λ) x =
      (exterior g).indicator (fun _ => β) x - Λ * N x := by
  filter_upwards [base_ae hN ε Λ,Lp.coeFn_zero ℝ 2 (dx g)] with x ha h₀
  rw [multiplier,reaction_second,h₀,Pi.zero_apply,bend_zero,ha]
  simp only [family]
  field_simp

theorem lifting (hp : Model (family g N ε β Λ)) :
    liftObs g (target hp) = (-(Λ/(β*ε))) • (bump hN - lapBump hN) := by
  have had : (exterior g).indicator (⇑(target hp)) =ᵐ[dx g]
      (exterior g).indicator (family g N ε β Λ).z :=
    (ae_eq_restrict_iff_indicator_ae_eq (exterior_measurable g)).mp
      (by rw [exterior_restrict]; exact target_ae hp)
  apply Lp.ext
  filter_upwards [liftObs_ae (target hp),had,bump_eq hN,lapBump_eq hN,
    Lp.coeFn_smul (-(Λ/(β*ε))) (bump hN - lapBump hN),Lp.coeFn_sub (bump hN) (lapBump hN)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₅,Pi.smul_apply,smul_eq_mul,h₆,Pi.sub_apply,h₃,h₄]
  by_cases hx : x ∈ exterior g
  · rw [indicator_of_mem hx]
    simp only [family,sub_eq_add_neg,add_comm]
  · obtain ⟨hz,hl⟩ := off_exterior hN hx
    rw [indicator_of_notMem hx,hz,hl,sub_zero,mul_zero]

end HeatSelection.Switch
