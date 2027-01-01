module

public import HeatProof.StretchValue

/-!
# Global selection for the actual Dirichlet heat equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


theorem Model.time_shift {P : Problem g} (hp : Model P) : ShiftLimit P := by
  apply hp.shift_of_stretch
  intro x s hs ε hε
  obtain ⟨C,_,h⟩ := hp.global_stretch ‖x‖
  filter_upwards [eventually_ge_atTop (1+2*s),
    eventually_ge_atTop (1+2*C*s^2/ε)] with T ht hε'
  have hT : 1 ≤ T-1 := by linarith only [hs,ht]
  have hp' : 0 < T-1 := zero_lt_one.trans_le hT
  have hd : s/(T-1) ≤ 1/2 :=
    (div_le_iff₀ hp').mpr (by linarith only [ht])
  have hd' : 0 ≤ s/(T-1) := div_nonneg (zero_le_one.trans hs) hp'.le
  obtain ⟨Q,hQ⟩ := h hT (le_refl ‖x‖)
  have h₁ := hQ (1+s/(T-1)) (by constructor <;> linarith only [hd,hd'])
  have h₂ := hQ (1-s/(T-1)) (by constructor <;> linarith only [hd,hd'])
  rw [add_mul,one_mul,div_mul_cancel₀ _ hp'.ne',
    show 1 + (T-1+s) = s+T by ring,show 1+(T-1) = T by ring] at h₁
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hp'.ne',
    show 1 + (T-1-s) = T-s by ring,show 1+(T-1) = T by ring] at h₂
  have h₃ : 2*C*s^2/(T-1) ≤ ε :=
    (div_le_iff₀ hp').mpr (by
      have hb := (div_le_iff₀ hε).mp (show 2*C*s^2/ε ≤ T-1 by linarith only [hε'])
      rwa [mul_comm ε])
  have h₄ := add_le_add h₁ h₂
  refine le_trans ?_ h₃
  refine le_trans (le_trans (le_of_eq (by ring)) h₄) (le_of_eq ?_)
  field_simp
  ring

theorem Model.has_correction {P : Problem g} (hp : Model P) : ∃ W, ValueLimit P W :=
  hp.time_shift.limit hp

/-- Theorem 1.1 with its full fixed-error test and the uniform exclusion alternative. -/
theorem theorem_1_1 (P : Problem g) (h : Model P) :
    WellPosed P ∧ (critical P).Nonempty ∧ IsCompact (critical P) ∧
    (∃ W : H g → ℝ, IsCorrection P W ∧
      (∀ R : ℝ, 0 ≤ R →
        TendstoUniformlyOn (fun T x => value P T x - rho P * T) W atTop
          (Metric.closedBall 0 R) ∧
        ∃ L, LipschitzOnWith L W (Metric.closedBall 0 R)) ∧
      ∀ (x : H g) (δ : ℝ), 0 ≤ δ → ∀ K : Set (H g), IsClosed K →
        (active P W x δ ⊆ K ↔ BoundedTime P x δ K)) ∧
    (rho P < m P → Away P) := by
  obtain ⟨W,hW⟩ := h.has_correction
  exact ⟨h.wellPosed,h.critical_nonempty,h.critical_compact,
    ⟨W,hW.correction h,fun R hR => ⟨hW R hR,hW.lipschitz h hR⟩,
      fun _ _ _ _ hk => hW.test h hk⟩,h.away⟩

end HeatSelection
