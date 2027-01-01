module

public import HeatProof.TangentMode

/-!
# Agreement of the two reduced eigenvalues with the reviewed simple poles
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral Local
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {a δ : ℝ} {d : Decay D} {X Y : E g}


namespace Fitted
variable {w} (h : Fitted w d a δ) {i : Bool} {s : ℝ} {z : E g}

theorem mode (hs : |s| ≤ δ) (he : Graph (w.V i) z (s • z)) :
    h.derivative.tangent (center w i) (coords D z) = z ∧
    h.derivative.linear (center w i) (coords D z) = s • coords D z := by
  rw [← h.generator i,h.lift i] at he
  exact ⟨h.derivative.tangent_mode (h.steady i) hs he,h.derivative.eigen (h.steady i) hs he⟩

theorem branches (hr : D.Root (w.V i) (w.rate i)) (hs : w.rate i ≤ δ) :
    let r := w.rate i
    let u := D.branch (w.V i) r
    let v := D.branch (w.V i) (-r)
    h.derivative.tangent (center w i) (coords D u) = u ∧
    h.derivative.tangent (center w i) (coords D v) = v ∧
    h.derivative.linear (center w i) (coords D u) = r • coords D u ∧
    h.derivative.linear (center w i) (coords D v) = (-r) • coords D v := by
  have hh := h.mode ((abs_of_pos hr.pos).le.trans hs) hr.eigen_pos
  have hk := h.mode (show |-(w.rate i)| ≤ δ by rw [abs_neg,abs_of_pos hr.pos]; exact hs) hr.eigen_neg
  exact ⟨hh.1,hk.1,hh.2,hk.2⟩

end Fitted

end Datum.Well
end HeatSelection.Switch
