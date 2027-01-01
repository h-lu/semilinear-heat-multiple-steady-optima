module

public import HeatProof.HeatFromArc

/-!
# Two heat equations with opposite time orientations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

variable {x : H g} {y z w v l : Path g}


def firstPart (X : ℝ → E g) : Path g := fun t => (X t).1
def lastPart (X : ℝ → E g) : Path g := fun t => (X t).2
def total (V : Mat g) (X f : ℝ → E g) (t : ℝ) := V (X t)+f t

theorem first_int (h : IntervalIntegrable X volume s t) :
    (∫ r in s..t, X r).1 = ∫ r in s..t, firstPart X r :=
  ((ContinuousLinearMap.fst ℝ (H g) (H g)).intervalIntegral_comp_comm h).symm

theorem last_int (h : IntervalIntegrable X volume s t) :
    (∫ r in s..t, X r).2 = ∫ r in s..t, lastPart X r :=
  ((ContinuousLinearMap.snd ℝ (H g) (H g)).intervalIntegral_comp_comm h).symm

theorem arc_zero : Arc (0 : Mat g) S X f ↔
    IntegralHeat S (firstPart X) (firstPart f) ∧
      ContinuousOn (lastPart X) S ∧ ContinuousOn (lastPart f) S ∧
      ∀ ⦃s t⦄, Icc s t ⊆ S → s ≤ t →
        Dirichlet (∫ r in s..t, lastPart X r)
          (lastPart X s - lastPart X t + ∫ r in s..t, lastPart f r) := by
  have he (hx : ContinuousOn X S) (hf : ContinuousOn f S) {s t} (hs : Icc s t ⊆ S)
      (ht : s ≤ t) :
      Graph (0 : Mat g) (∫ r in s..t, X r) (X t-X s-∫ r in s..t, f r) ↔
      Dirichlet (∫ r in s..t, firstPart X r)
          (firstPart X t - firstPart X s - ∫ r in s..t, firstPart f r) ∧
      Dirichlet (∫ r in s..t, lastPart X r)
          (lastPart X s - lastPart X t + ∫ r in s..t, lastPart f r) := by
    simp only [Graph,zero_apply,Prod.fst_sub,Prod.fst_zero,Prod.snd_zero,Prod.snd_sub,sub_zero,
      zero_sub,neg_sub,first_int (on_integrable hx hs ht),last_int (on_integrable hx hs ht),
      first_int (on_integrable hf hs ht),last_int (on_integrable hf hs ht)]
    rw [show (∫ r in s..t, lastPart f r) - ((X t).2-(X s).2) =
      (X s).2-(X t).2+(∫ r in s..t, lastPart f r) by abel]
    rfl
  constructor
  · intro h
    exact ⟨⟨h.cont.fst,h.force.fst,fun _ _ hs ht => ((he h.cont h.force hs ht).mp
      (h.eq hs ht)).1⟩,h.cont.snd,h.force.snd,fun _ _ hs ht => ((he h.cont h.force hs ht).mp
      (h.eq hs ht)).2⟩
  rintro ⟨⟨hx,hf,h⟩,hy,hk,h'⟩
  have ha : ContinuousOn X S := hx.prodMk hy
  have hb : ContinuousOn f S := hf.prodMk hk
  exact ⟨ha,hb,fun _ _ hs ht => (he ha hb hs ht).mpr ⟨h hs ht,h' hs ht⟩⟩

theorem arc_total : Arc V S X f ↔ Arc 0 S X (total V X f) ∧ ContinuousOn f S := by
  constructor
  · intro h
    exact ⟨by simpa only [sub_zero] using! h.move 0,h.force⟩
  rintro ⟨h,hf⟩
  apply (h.move V).congr (fun _ _ => rfl)
  intro t _
  simp [total]

end Spectral
end HeatSelection.Switch
