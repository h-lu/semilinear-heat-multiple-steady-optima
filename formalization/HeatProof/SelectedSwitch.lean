module

public import HeatProof.ResidenceShare

/-!
# Compulsory switching with the exact index and the same adjoint across the cut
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


theorem uniform_fraction (hs : h.sigma u ≤ -w.d) :
    ∃ B, 0 < B ∧ ∀ᶠ T in atTop, ∀ X, h.Frame T X → (X 0).1 = u →
      ∃ s, h.Split T X s ∧ |s-share w.tuning (h.index u)*T| ≤ B := by
  apply h.uniform_runs u (Q := fun B T X =>
    ∃ s, h.Split T X s ∧ |s-share w.tuning (h.index u)*T| ≤ B)
  · rintro _ _ _ _ hab ⟨s,j,hh⟩
    exact ⟨s,j,hh.trans hab⟩
  exact fun F Z i hu => i.fraction hu hs

theorem switches (hu : BoundedBy u K) (hs : h.sigma u ≤ -w.d) :
    Switches w.task u w.tuning (h.index u) := by
  obtain ⟨S,hS,hb⟩ := w.model.optimal_system P.nn
  obtain ⟨C,μ,hC,hμ,hh⟩ := h.both_tubes hS
  obtain ⟨B,hB,hi⟩ := h.uniform_fraction hs
  obtain ⟨T₀,ht⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (h.frames.and (hi.and hh)))
  refine ⟨h.index_cases _,(h.shares _).1,(h.shares _).2,C,μ,B,T₀,hC,hμ,hB.le,(ht _ le_rfl).1,?_⟩
  intro T hT f y ho
  obtain ⟨_,hf,hj,hk⟩ := ht T hT
  obtain ⟨p,hp⟩ := hb hu ho
  have hm : w.Best K T (w.optPath y p) := by
    refine ⟨Well.shot_of_system hp hS P.nn hu,f,?_,hp.input.mono fun _ h' => w.input_eq h'⟩
    change Optimal w.task T (y 0) f y
    rwa [ho.1.2.2.2.1]
  obtain ⟨s,i,he⟩ := hj _ (hf _ hm) ho.1.2.2.2.1
  obtain ⟨v,hv⟩ := hp.represent
  exact ⟨s,p,v,i.bounds.1,i.bounds.2,he,hp.adj,hv,hk hp hv i⟩

theorem switch_class (hu : BoundedBy u K) (hs : h.sigma u ≤ -w.d) :
    ∃ n : ℕ, (n = 1 ↔ h.sigma u < -w.d) ∧ (n = 2 ↔ h.sigma u = -w.d) ∧
      Switches w.task u w.tuning n :=
  ⟨_,h.index_left _,h.index_tie hs,h.switches hu hs⟩

end Prepared

end Settings

end Datum
end HeatSelection.Switch
