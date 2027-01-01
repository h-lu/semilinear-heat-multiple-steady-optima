module

public import HeatProof.StateProjection

/-!
# Full optimality, with the same representative as the shifted pair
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
namespace Datum.Well
variable {D : Datum g} (w : D.Well) {T R s t : ℝ} {x : H g} {y p : Path g} {u : Input g}


variable {K : ℝ} {X : ℝ → E g}

def effort (_w : D.Well) (X : ℝ → E g) (t : ℝ) := cut (du_le_dx D.hg) (X t).2

structure Best (K T : ℝ) (X : ℝ → E g) : Prop extends w.Shot K T X where
  optimal : ∃ u, Optimal w.task T (X 0).1 u (firstPart X) ∧
    w.effort X =ᵐ[dt 0 T] u

theorem optimal_best (hk : 0 ≤ K) (hx : BoundedBy x K) (ho : Optimal w.task T x u y) :
    ∃ p, Adjoint w.task T y p ∧ (∃ v, Represents T u p v) ∧
      w.Best K T (w.optPath y p) ∧ w.effort (w.optPath y p) =ᵐ[dt 0 T] u := by
  obtain ⟨p,hp,hv,hs,he⟩ := w.optimal_shot hk hx ho
  refine ⟨p,hp,hv,⟨hs,u,?_,he⟩,he⟩
  change Optimal w.task T (y 0) u y
  rwa [ho.1.2.2.2.1]

theorem best_exists (hk : 0 ≤ K) (hx : BoundedBy x K) (ht : 0 ≤ T) :
    ∃ X, w.Best K T X ∧ (X 0).1 = x := by
  obtain ⟨u,y,ho,_⟩ := w.model.optimal_exists ht x
  obtain ⟨p,_,_,hb,_⟩ := w.optimal_best hk hx ho
  exact ⟨_,hb,ho.1.2.2.2.1⟩

theorem visit (K : ℝ) {b : D.Bounds} {m : b.Margin} (h : Bounds.Valid m w)
    {η : ℝ} (he : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {T : ℝ} {X : ℝ → E g}, w.Best K T X → ∀ s, 1 ≤ s → s+M ≤ T →
      ∃ t ∈ Icc s (s+M), ∃ i : Bool, ‖(X t).1-(w.point i).1‖ < η := by
  obtain ⟨M,hM,hm⟩ := w.model.visit_window (K*‖ones g‖) he
  refine ⟨M,hM,?_⟩
  intro T X hb s hs ht
  obtain ⟨u,ho,_⟩ := hb.optimal
  obtain ⟨r,hr,c,hc,hh⟩ := hm hb.state.norm_le ho s hs ht
  rw [h.critical_eq,mem_insert_iff,mem_singleton_iff] at hc
  rw [dist_eq_norm] at hh
  refine ⟨r,hr,?_⟩
  rcases hc with rfl|rfl
  · exact ⟨true,hh⟩
  exact ⟨false,hh⟩

end Datum.Well
end HeatSelection.Switch
