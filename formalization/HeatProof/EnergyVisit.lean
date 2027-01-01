module

public import HeatProof.BestPath

/-!
# Small conserved energy from a single state visit in a long interior interval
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
namespace Datum.Bounds.Patch
open Params
variable {D : Datum g} {b : Bounds D} {m : Margin b} {w : D.Well}
    {d : Decay D} {a δ q v s t r : ℝ} (h : Patch m w d a δ) {x y : Spectral.Phase}

variable {τ L U K T M R : ℝ} {X Y : ℝ → E g} {z : ℝ → Spectral.Phase}


theorem well_inside (i : Bool) : ‖(w.location i,(0:ℝ))‖ ≤ h.extent := by
  rw [Prod.norm_def,Real.norm_eq_abs,norm_zero]
  have hp := h.pos
  refine max_le ?_ hp.le
  cases i
  · simpa [Well.location] using hp.le
  simp only [Well.location,↓reduceIte,abs_neg,abs_of_pos w.d_pos]
  linarith only [h.scale,hp]

theorem well_energy (i : Bool) : h.energy (w.location i,0) = 0 := by
  have ht := h.energy_line (show |w.location i| ≤ h.extent from
    (max_le_iff.mp (h.well_inside i)).1)
  have hp : wellsProduct w (w.location i) = 0 := by cases i <;> simp [wellsProduct,Well.location]
  rw [hp] at ht
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  exact le_antisymm ht.2 ht.1

theorem near_energy {η : ℝ} (he : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Spectral.Phase, ∀ i : Bool,
      ‖x-(w.location i,0)‖ < ρ → |h.energy x| < η := by
  have hh (i : Bool) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Spectral.Phase,
      ‖x-(w.location i,0)‖ < ρ → |h.energy x| < η := by
    obtain ⟨ρ,hρ,hh⟩ := Metric.continuousAt_iff.mp
      (h.energy_deriv (h.well_inside i)).continuousAt _ he
    refine ⟨ρ,hρ,fun x hx => ?_⟩
    rw [← dist_eq_norm] at hx
    simpa only [Real.dist_eq,h.well_energy,sub_zero] using hh hx
  obtain ⟨a,ha,hh'⟩ := hh true
  obtain ⟨b,hb,hu⟩ := hh false
  refine ⟨_,lt_min ha hb,fun x i hx => ?_⟩
  cases i
  · exact hu _ (lt_min_iff.mp hx).2
  exact hh' _ (lt_min_iff.mp hx).1

namespace Strip
variable {h} (i : h.Strip τ L U X)
include i

theorem visit_close (hv : h.Visible) (ht : t ∈ Icc L U) (j : Bool) :
    D.spread/6*‖h.spine X L U t-(w.location j,0)‖ ≤
      Sheet.trackingFactor d τ*innerSize b d δ a τ*Real.exp (-τ*clearance L U t) +
        ‖(X t).1-(w.point j).1‖ := by
  apply (h.restore_lower hv _ _).trans
  rw [h.restore_point]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (X t).1 _).trans
  rw [norm_sub_rev]
  exact add_le_add ((norm_fst_le (X t-h.restore (h.spine X L U t))).trans (i.close ht)) le_rfl

end Strip

end Datum.Bounds.Patch
end HeatSelection.Switch
