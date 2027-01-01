module

public import HeatProof.InnerLinearization

/-!
# Finite-time derivative of the normalized phase difference near coalescence
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {d : Decay D}
    {a δ τ θ K L M s t r q v R : ℝ} {p : Mode g}

namespace Sample
variable (u : Sample m d a δ τ θ)

variable {U : ℕ → Sample m d a δ τ θ} {σ : ℕ → ℕ}


def dz (t : ℝ) :=
  u.z • (u.h.dynamics (u.h.flight u.x t)-u.h.dynamics (u.h.flight u.y t))

theorem deriv (t : ℝ) : HasDerivAt u.Z (u.dz t) t :=
  ((u.h.flight_deriv u.x t).sub (u.h.flight_deriv u.y t)).const_smul u.z

def growth (d : Decay D) (δ B : ℝ) := 18*‖coords D‖*d.coeff δ*Real.exp (δ*B)

theorem gain (d : Decay D) (hδ : 0 < δ) (B : ℝ) : 0 ≤ growth d δ B := by
  have hh := zero_le_one.trans (d.coeff_large hδ)
  unfold growth
  positivity

theorem flow_bound (x y : Spectral.Phase) (ht : |t| ≤ M) :
    ‖u.h.flight x t-u.h.flight y t‖ ≤ growth d δ M*‖x-y‖ := by
  have hp := u.h.planeLift.pos
  have hh := zero_le_one.trans (d.coeff_large hp)
  apply (u.h.flight_bound _ _ _).trans
  unfold growth
  rw [mul_right_comm _ ‖x-y‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hp.le)) (by positivity)) (norm_nonneg _)

theorem flow_size (x : Spectral.Phase) (ht : |t| ≤ M) :
    ‖u.h.flight x t‖ ≤ growth d δ M*‖x‖ := by
  have he := u.flow_bound x (u.w.location false,0) ht
  rw [u.h.flight_fixed] at he
  simpa only [Well.location,Bool.false_eq_true,not_false_eq_true,ite_false,
    Prod.mk_zero_zero,sub_zero] using he

theorem phase_bound (ht : |t| ≤ M) : ‖u.Z t‖ ≤ growth d δ M := by
  rw [u.Z_norm]
  apply (mul_le_mul_of_nonneg_left (u.flow_bound _ _ ht) u.pos.le).trans
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (gain _ u.h.planeLift.pos _) u.second

theorem linear_limit (hw : Small (fun n => (U n).w))
    (hx : Tendsto (fun n => (U n).x) atTop (𝓝 0))
    (hy : Tendsto (fun n => (U n).y) atTop (𝓝 0))
    (M : ℝ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ M →
      ‖(U n).dz t-nilpotent ((U n).Z t)‖ ≤ η := by
  have hn := gain d (U 0).h.planeLift.pos M
  let c := η/(growth d δ M+1)
  have hc : 0 < c := by unfold c;positivity
  obtain ⟨R,hR,hr⟩ := inner_lim m d δ (U 0).h.fit.positive hc
  have h₁ := hx.norm.const_mul (growth d δ M)
  have h₂ := hy.norm.const_mul (growth d δ M)
  simp only [norm_zero,mul_zero] at h₁ h₂
  filter_upwards [hr.on_seq hw,h₁.eventually_le_const hR,h₂.eventually_le_const hR]
    with n hk hn' hn'' t ht
  have hh := hk (U n).h (((U n).flow_size _ ht).trans hn') (((U n).flow_size _ ht).trans hn'')
  rw [dz,Z,map_smul,← smul_sub,norm_smul_of_nonneg (U n).pos.le]
  apply (mul_le_mul_of_nonneg_left hh (U n).pos.le).trans
  rw [mul_left_comm,← (U n).Z_norm]
  exact (mul_le_mul_of_nonneg_left (((U n).phase_bound ht).trans
    (le_add_of_nonneg_right zero_le_one)) hc.le).trans_eq (div_mul_cancel₀ _ (by positivity))

end Sample
end Datum.Bounds.Patch
end HeatSelection.Switch
