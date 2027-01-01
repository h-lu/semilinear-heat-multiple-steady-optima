module

public import HeatProof.FinalVisit

/-!
# Zero is active at every admitted datum and the forward score is exact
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
namespace Datum
open Bounds Bounds.Patch
variable {D : Datum g} {K : ℝ} {w : D.Well}

namespace Settings
variable (P : Settings D K) {x y z : Spectral.Phase} {s t r T U B A c e : ℝ}
    {X Y : ℝ → E g} {v u : H g}

namespace Prepared
variable {P} (h : P.Prepared w)

variable {W : H g → ℝ} {R : ℝ} {a b : Input g} {f j p q : Path g}
include h


theorem critical_a : w.a ∈ critical w.task := by
  rw [Well.task,h.h.valid.critical_eq];exact mem_insert _ _

theorem critical_zero : 0 ∈ critical w.task := by
  rw [Well.task,h.h.valid.critical_eq];simp

theorem zero_price (hl : ValueLimit w.task W) (hu : BoundedBy u K) :
    (W u : EReal) = HeatSelection.d w.task u 0 + (W 0 : EReal) := by
  have hh (n : ℕ) : ∃ T : ℝ, ∃ a f t, Optimal w.task T u a f ∧ t ∈ Icc 0 T ∧
      (n:ℝ) ≤ T-t ∧ ‖f t‖ < Interpolation.mesh n := by
    obtain ⟨T,ht,he,hf⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (h.frames.and (h.final_visit (Nat.cast_nonneg n) (Interpolation.mesh_pos n)))).exists
    obtain ⟨a,f,ho,_⟩ := w.model.optimal_exists ht u
    obtain ⟨p,_,_,hi,_⟩ := w.optimal_best P.nn hu ho
    obtain ⟨t,hm⟩ := hf _ (he _ hi)
    exact ⟨T,a,f,t,ho,hm⟩
  choose F V Y t hy ht hf hm using hh
  have hi := hl.visit_active (V := V) (Y := Y) (p := t) (Durs := F) w.model
    h.critical_zero (fun n => (hy n).1) ht (tendsto_atTop_mono hf tendsto_natCast_atTop_atTop)
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hm n).le) Interpolation.mesh_tendsto)) (tendsto_const_nhds (x := (0:ℝ)))
    (fun n => sub_nonpos.mpr (hy n).cost_eq.le)
  have he := hi.2
  rw [hl.exit w.model h.critical_zero,add_zero] at he
  exact le_antisymm (hl.price_le w.model _ h.critical_zero) he

theorem forward_price (hl : ValueLimit w.task W) (ha : BoundedBy w.a K) :
    HeatSelection.d w.task w.a 0 + HeatSelection.e w.task 0 = HeatSelection.e w.task w.a := by
  rw [hl.exit w.model h.critical_zero,hl.exit w.model h.critical_a,← h.zero_price hl ha]

theorem reverse_price (hl : ValueLimit w.task W) (ha : BoundedBy w.a K) :
    (W 0 : EReal) < HeatSelection.d w.task 0 w.a + (W w.a : EReal) := by
  rw [← hl.exit w.model h.critical_zero,← hl.exit w.model h.critical_a]
  exact h.h.valid.score_reverse hl (h.forward_price hl ha)

end Prepared

end Settings

end Datum
end HeatSelection.Switch
