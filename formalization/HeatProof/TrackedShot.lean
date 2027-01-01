module

public import HeatProof.TrackedInterval

/-!
# Construction of the tracked interval for every sufficiently long optimum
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


open PrincipalHeat

def Covered (b : Bounds D) (d : Decay D) (δ a τ : ℝ) (p : Mode g) (K L : ℝ) (w : D.Well) :=
  ∀ (T : ℝ) (X : ℝ → E g), w.Shot K T X → ∀ r ∈ Icc L (T-p.lag w-L),
    ‖X r‖ ≤ innerSize b d δ a τ ∧ PairBound (X r) (innerSize b d δ a τ)

theorem cover (b : Bounds D) (d : Decay D) (δ : ℝ) (ha : 0 < a) (ht : 0 < τ)
    (p : Mode g) (K : ℝ) :
    ∃ L : ℝ, 1 < L ∧ ForSmall (Covered b d δ a τ p K L) :=
  Well.localize D p K _ (inner_pos b d δ ha ht)

theorem tracked {p : Mode g} (ht : h.planeLift.Tracks τ)
    (hc : Covered b d δ a τ p K L w) (hl : 1 < L)
    (hu : L ≤ T-p.lag w-L) (hs : w.Shot K T X) : h.Strip τ L (T-p.lag w-L) X := by
  have hh := hc T X hs
  have hi : Icc L (T-p.lag w-L) ⊆ Icc 0 T :=
    Icc_subset_Icc (by linarith only [hl]) (by linarith only [hl,p.lag_nn w])
  exact ⟨hu,ht,hs.motion.localize h.fit.toValid hi
    (fun r hr => (hh r hr).2.mono (min_le_left _ _)),fun r hr => (hh r hr).1⟩

def diffFactor (d : Decay D) (δ a τ : ℝ) (w : D.Well) (b : Bounds D) :=
  Sheet.Jet.compareFactor d τ (w.params.L a) (w.params.K a) (innerSize b d δ a τ)

namespace Strip
variable {h} (i : h.Strip τ L U X)
include i

theorem factor_pos : 0 < diffFactor d δ a τ w b :=
  h.jet.compare_pos i.track i.size.le

theorem difference (j : h.Strip τ L U Y) (hr : ∀ r ∈ Icc L U, ‖X r-Y r‖ ≤ R)
    (ht : t ∈ Icc L U) :
    ‖X t-Y t-(h.restore (h.spine X L U t)-h.restore (h.spine Y L U t))‖ ≤
      diffFactor d δ a τ w b*R*Real.exp (-τ*clearance L U t) := by
  rw [spine,spine,h.restore_follow,h.restore_follow,← decay_eq]
  exact h.jet.track_difference i.track i.orbit j.orbit Subset.rfl (middle i.ordered)
    (by linarith) (by linarith) (i.bound L (left_mem_Icc.mpr i.ordered))
    (i.bound U (right_mem_Icc.mpr i.ordered)) hr t ht

theorem sup (ht : Icc (t-1) (t+1) ⊆ Icc L U) :
    PairBound (h.restore (h.spine X L U t)-X t)
      (Sheet.supTrack d τ*innerSize b d δ a τ*Real.exp (-τ*clearance L U t)) := by
  rw [spine,h.restore_follow,← decay_eq]
  exact h.planeLift.track_sup i.track i.orbit Subset.rfl (middle i.ordered)
    (by linarith) (by linarith) (i.bound L (left_mem_Icc.mpr i.ordered))
    (i.bound U (right_mem_Icc.mpr i.ordered)) t ht

end Strip

end Datum.Bounds.Patch
end HeatSelection.Switch
