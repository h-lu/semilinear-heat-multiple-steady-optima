module

public import HeatProof.ThresholdDrop

/-!
# The infimum over the actual stationary quotient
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


def quotients (ε β : ℝ) : Set ℝ :=
  {l | ∃ y u, D.Static ε y u ∧ 0 < D.readout y ∧
    ‖u‖^2 + β*‖observe g y‖^2 = l*D.readout y}

def level (ε β : ℝ) := sInf (D.quotients ε β)

structure Range (ε β : ℝ) : Prop where
  ep : 0 < ε
  small : ε ≤ 1
  bp : 0 < β
  strict : β < D.drop.choose*ε^2

variable {D} {y : H g} {u : U g} {l : ℝ}

theorem Range.modulus (h : D.Range ε β) : |ε| ≤ 1 := (abs_of_pos h.ep).le.trans h.small

theorem Range.model (h : D.Range ε β) (l : ℝ) : Model (family g D.N ε β l) :=
  Switch.model D.hg D.test h.modulus h.bp l

theorem Range.competitor (h : D.Range ε β) : ∃ l ∈ D.quotients ε β, l < D.threshold := by
  obtain ⟨y,u,hy,he⟩ := D.drop.choose_spec.2 ε β h.ep h.small h.bp h.strict
  have hb := h.bp
  have hp := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) he) D.threshold_pos.le
  exact ⟨_,⟨y,u,hy,hp,(div_mul_cancel₀ _ hp.ne').symm⟩,(div_lt_iff₀ hp).mpr he⟩

theorem Range.below (h : D.Range ε β) (hl : l ∈ D.quotients ε β) : 0 < l := by
  obtain ⟨y,u,hy,hp,he⟩ := hl
  have hb := h.bp
  have hn : u ≠ 0 := by
    intro hu
    have hz := D.readout_bound h.modulus hy
    rw [hu,norm_zero,mul_zero] at hz
    exact hp.not_ge hz
  have hh := norm_pos_iff.mpr hn
  exact pos_of_mul_pos_left (he ▸ (show 0 < ‖u‖^2+β*‖observe g y‖^2 by positivity)) hp.le

theorem Range.bdd (h : D.Range ε β) : BddBelow (D.quotients ε β) :=
  ⟨0,fun _ hl => (h.below hl).le⟩

theorem Range.level_lt (h : D.Range ε β) : D.level ε β < D.threshold := by
  obtain ⟨l,hl,he⟩ := h.competitor
  exact (csInf_le h.bdd hl).trans_lt he

theorem Range.lower (h : D.Range ε β) (hy : D.Static ε y u) :
    D.level ε β * D.readout y ≤ ‖u‖^2 + β*‖observe g y‖^2 := by
  have hb := h.bp
  rcases (D.readout_nn y).eq_or_lt with hz|hp
  · rw [← hz,mul_zero]
    positivity
  exact (le_div_iff₀ hp).mp (csInf_le h.bdd ⟨y,u,hy,hp,(div_mul_cancel₀ _ hp.ne').symm⟩)

theorem Range.control_bound (h : D.Range ε β) (hy : D.Static ε y u)
    (he : ‖u‖^2 + β*‖observe g y‖^2 ≤ l*D.readout y) (hl : 0 ≤ l) :
    ‖u‖ ≤ l*(2*‖bump D.test‖*size g) := by
  have hb := h.bp
  have hk := size_pos D.hg
  rcases (norm_nonneg u).eq_or_lt with h₀|h₀
  · rw [← h₀]; positivity
  apply (mul_le_mul_iff_left₀ h₀).mp
  linarith only [he,mul_le_mul_of_nonneg_left (D.readout_bound h.modulus hy) hl,
    mul_nonneg hb.le (sq_nonneg ‖observe g y‖)]

theorem Range.separate (h : D.Range ε β) (hy : D.Static ε y u)
    (he : ‖u‖^2 + β*‖observe g y‖^2 ≤ l*D.readout y) (hl : 0 ≤ l) (hu : u ≠ 0) :
    1 ≤ l * (D.gain + ε*loss g ‖D.mulN‖*‖u‖) := by
  have hh := D.readout_upper h.modulus hy
  rw [abs_of_pos h.ep] at hh
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp
  linarith only [he,mul_le_mul_of_nonneg_left hh hl,
    mul_nonneg h.bp.le (sq_nonneg ‖observe g y‖)]

end Datum
end HeatSelection.Switch
