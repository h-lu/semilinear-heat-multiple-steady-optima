module

public import HeatProof.RatioAttained

/-!
# A single fixed target with two tied global stationary minimizers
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


def task (ε β : ℝ) := family g D.N ε β (D.level ε β)

/-- A nonzero globally minimizing steady triple of the actual tuned problem. -/
structure Well where
  ε : ℝ
  β : ℝ
  range : D.Range ε β
  a : H g
  b : U g
  p : H g
  ne : b ≠ 0
  triple : Triple (D.task ε β) a b p

variable {D} {a : H g} {b : U g}

theorem Range.price (h : D.Range ε β) (hs : D.Static ε a b) :
    2*(running (D.task ε β) a b - running (D.task ε β) 0 0) =
      ‖b‖^2 + β*‖observe g a‖^2 - D.level ε β*D.readout a := by
  rw [task,steady_price D.test (h.model _) h.ep hs,D.psi_eq]

theorem Range.zero (h : D.Range ε β) : (0,0) ∈ optima (D.task ε β) := by
  refine ⟨Steady.zero (h.model _),?_⟩
  intro x v hs
  have hs' : D.Static ε x v := hs
  change running (D.task ε β) 0 0 ≤ _
  linarith only [h.price hs',h.lower hs']

theorem Range.minimum (h : D.Range ε β) :
    m (D.task ε β) = running (D.task ε β) 0 0 := by
  have hm := (h.model (D.level ε β)).m_least
  obtain ⟨x,v,hx,he⟩ := hm.1
  exact (hm.2 ⟨0,0,h.zero.1,rfl⟩).antisymm ((h.zero.2 _ _ hx).trans_eq he.symm)

theorem Range.opt_iff (h : D.Range ε β) :
    (a,b) ∈ optima (D.task ε β) ↔
      D.Static ε a b ∧ ‖b‖^2 + β*‖observe g a‖^2 = D.level ε β*D.readout a := by
  constructor
  · intro hs
    have he : running (D.task ε β) a b = running (D.task ε β) 0 0 :=
      (hs.2 _ _ h.zero.1).antisymm (h.zero.2 _ _ hs.1)
    exact ⟨hs.1,by linarith only [h.price (show D.Static ε a b from hs.1),he]⟩
  · rintro ⟨hs,he⟩
    have hl : running (D.task ε β) a b = running (D.task ε β) 0 0 :=
      by linarith only [h.price hs,he]
    exact ⟨hs,fun x v hx => hl.le.trans (h.zero.2 _ _ hx)⟩

theorem Range.costate (h : D.Range ε β) (ho : (a,b) ∈ optima (D.task ε β)) :
    ∃ p, Triple (D.task ε β) a b p := by
  have hp : Model (D.task ε β) := h.model _
  obtain ⟨u,p,ht⟩ := hp.triple (show a ∈ wells _ from ⟨(a,b),ho,rfl⟩)
  have he : u = b := ht.1.1.input_unique ho.1 D.hg
  exact ⟨p,he ▸ ht⟩

theorem Range.well (h : D.Range ε β) :
    ∃ w : D.Well, w.ε = ε ∧ w.β = β := by
  obtain ⟨a,b,hs,hb,he⟩ := h.tied
  obtain ⟨p,ht⟩ := h.costate (h.opt_iff.mpr ⟨hs,he⟩)
  exact ⟨⟨ε,β,h,a,b,p,hb,ht⟩,rfl,rfl⟩

end Datum
end HeatSelection.Switch
