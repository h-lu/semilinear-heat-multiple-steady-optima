module

public import HeatProof.SecantDiagonal

/-!
# An L² inequality for the full perturbation of the reference Hamiltonian
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum
variable {D : Datum g} {H₀ K c α C : ℝ} {J X Y F : E g}


/-- A bound stable under arbitrary common rescalings of the differences. -/
structure Sector (H₀ ε : ℝ) (J F : E g) : Prop where
  large : 1 ≤ H₀
  pos : 0 < ε
  unit : ε ≤ 1
  state : ‖F.1‖ ≤ ε*‖J‖
  pairing : ‖F‖^2 ≤ 2*H₀*⟪J.1,F.2⟫_ℝ + (1+14*H₀^2)*ε*‖J‖^2

theorem Sector.scale (h : Sector H₀ ε J F) (r : ℝ) : Sector H₀ ε (r • J) (r • F) := by
  refine ⟨h.large,h.pos,h.unit,?_,?_⟩
  · rw [Prod.smul_fst,norm_smul,norm_smul,mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left h.state (norm_nonneg _)
  rw [Prod.smul_fst,Prod.smul_snd,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left h.pairing (sq_nonneg r)]

theorem sector_of_ae (hl : 1 ≤ H₀) (hp : 0 < ε) (hu : ε ≤ 1) (hf : ‖F.1‖ ≤ ε*‖J‖)
    (hd : ∀ᵐ ξ ∂dx g, ∃ A B : ℝ, -ε*H₀ ≤ A ∧ A ≤ H₀ ∧ |B| ≤ ε ∧
      F.2 ξ = A*J.1 ξ+B*J.2 ξ) : Sector H₀ ε J F := by
  refine ⟨hl,hp,hu,hf,?_⟩
  have hi := norm_sq_integrable (Lp.memLp J.1)
  have hj := norm_sq_integrable (Lp.memLp J.2)
  have hk := (L2.integrable_inner (𝕜 := ℝ) J.1 F.2).const_mul (2*H₀)
  have hm := (hi.add hj).const_mul (7*H₀^2*ε)
  simp only [Pi.add_def] at hm
  have hd' := integral_mono_ae (norm_sq_integrable (Lp.memLp F.2)) (hk.add hm) (by
    filter_upwards [hd] with ξ he
    obtain ⟨A,B,ha,hb,hc,he⟩ := he
    simp only [Pi.add_apply,Real.norm_eq_abs,sq_abs,Real.inner_apply,he]
    exact secant_square hl hp hu ha hb hc)
  simp only [Pi.add_apply] at hd'
  rw [integral_add hk hm,integral_const_mul,integral_const_mul,integral_add hi hj,
    ← L2.inner_def,← norm_sq_L2,← norm_sq_L2,← norm_sq_L2] at hd'
  have he := pow_le_pow_left₀ (norm_nonneg _) hf 2
  rw [mul_pow] at he
  have hq : ‖F‖^2 ≤ ‖F.1‖^2+‖F.2‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖F.1‖ ‖F.2‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h];exact le_add_of_nonneg_right (sq_nonneg _)
  have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le J) 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le J) 2
  linarith only [hd',hq,he,mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith only [hp,hu])
    (sq_nonneg ‖J‖),mul_le_mul_of_nonneg_left (add_le_add ha hb)
      (show 0 ≤ 7*H₀^2*ε by positivity)]

theorem Well.Shot.sector {T t : ℝ} {w : D.Well} {X : ℝ → E g}
    (h : w.Shot K T X) (hw : w.Slim) (ht : t ∈ Icc 0 T) (Y : E g) :
    Sector (Well.span D K) w.ε (Y-X t) (w.params.force Y-w.params.force (X t)) :=
  sector_of_ae (Well.span_large D h.nn) w.ep w.range.small
    ((w.force_fst_dist _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) w.ep.le))
      (h.diagonal hw ht Y)

end Datum
end HeatSelection.Switch
