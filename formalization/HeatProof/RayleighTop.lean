module

public import HeatProof.BumpMoment

/-!
# Attainment at the first loss of coercivity
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Datum
variable (D : Datum g)


def readings : Set ℝ := {r | ∃ u : U g, ‖u‖ ≤ 1 ∧ D.moment (transfer D.hg u) = r}
def gain := sSup D.readings
def threshold := D.gain⁻¹

theorem bounded_readings : BddAbove D.readings := by
  refine ⟨‖D.mulN‖,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (D.moment_bound _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) ((transfer_le D.hg u).trans hu)))

theorem moment_le (u : U g) (hu : ‖u‖ ≤ 1) : D.moment (transfer D.hg u) ≤ D.gain :=
  le_csSup D.bounded_readings ⟨u,hu,rfl⟩

theorem top : ∃ u : U g, ‖u‖ ≤ 1 ∧ D.moment (transfer D.hg u) = D.gain := by
  obtain ⟨f,_,hf,he⟩ := exists_seq_tendsto_sSup
    (show D.readings.Nonempty from ⟨_,0,by simp,rfl⟩) D.bounded_readings
  choose u hu hm using he
  obtain ⟨v,σ,hσ,hv,ht⟩ := transfer_compact D.hg hu
  refine ⟨v,hv.norm_le (Eventually.of_forall fun n => hu (σ n)),?_⟩
  apply tendsto_nhds_unique ((D.cont_moment.tendsto _).comp ht)
  exact (hf.comp hσ.tendsto_atTop).congr' (Eventually.of_forall fun n => (hm (σ n)).symm)

theorem quotient (u : U g) : D.moment (transfer D.hg u) ≤ D.gain * ‖u‖^2 := by
  by_cases hn : u = 0
  · simp [hn,moment]
  have h : 0 < ‖u‖ := norm_pos_iff.mpr hn
  have h₁ := D.moment_le (‖u‖⁻¹ • u) (by rw [norm_smul_of_nonneg (by positivity),
    inv_mul_cancel₀ h.ne'])
  rw [map_smul,D.moment_smul,inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm] at h₁
  exact h₁

theorem gain_pos : 0 < D.gain := by
  obtain ⟨u,hne,hp⟩ := positive_input D.hg
  have hh : 0 < D.moment (transfer D.hg u) := D.weighted_input hp hne hp hne
  exact pos_of_mul_pos_left (hh.trans_le (D.quotient u)) (sq_nonneg _)

theorem threshold_pos : 0 < D.threshold := inv_pos.mpr D.gain_pos

theorem base_le (u : U g) : D.threshold * D.moment (transfer D.hg u) ≤ ‖u‖^2 :=
  (inv_mul_le_iff₀ D.gain_pos).mpr (D.quotient u)

def Principal (u : U g) := ‖u‖ = 1 ∧ D.threshold * D.moment (transfer D.hg u) = 1

theorem principal_exists : ∃ u, D.Principal u := by
  obtain ⟨u,hu,hg⟩ := D.top
  have h₁ : D.threshold * D.moment (transfer D.hg u) = 1 := by
    rw [threshold,hg,inv_mul_cancel₀ D.gain_pos.ne']
  exact ⟨u,hu.antisymm (by nlinarith only [D.base_le u,h₁,norm_nonneg u]),h₁⟩

end Datum
end HeatSelection.Switch
