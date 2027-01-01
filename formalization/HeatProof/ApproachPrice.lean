module

public import HeatProof.TightPrices

/-!
# Long near-arrivals with vanishing defect at equality of a directed score
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs r : ℕ → ℝ}


theorem ValueLimit.price_sequence (hl : ValueLimit P W) (hp : Model P) (hc : c ∈ critical P)
    (he : (W x : EReal) = d P x c + (W c : EReal)) :
    ∃ (F : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g) (r : ℕ → ℝ),
      Tendsto F atTop atTop ∧ (∀ n, Heat P (F n) x (V n) (Y n)) ∧
      Tendsto (fun n => Y n (F n)) atTop (𝓝 c) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, defect P W (V n) (Y n) 0 (F n) ≤ r n := by
  obtain ⟨a,ha⟩ := hp.price_finite hc x
  rw [ha,← EReal.coe_add,EReal.coe_eq_coe_iff] at he
  obtain ⟨η,F,V,Y,q,_,hy,hq,he',ht,ho⟩ := hp.long_entry hc isClosed_empty
    (notMem_empty _) ha
  have hh : Tendsto F atTop atTop := by
    apply tendsto_atTop_mono _ ho
    intro n
    simpa only [sub_zero] using outside_le ∅ η (Y n) (hy n).1
  have hi := (hq.add (((hl.continuous hp).tendsto _).comp ht)).sub_const (W x)
  rw [← he,sub_self] at hi
  refine ⟨F,V,Y,_,hh,hy,ht,hi,?_⟩
  intro n
  rw [defect_full,(hy n).2.2.2.1]
  exact sub_le_sub (add_le_add (he' n) le_rfl) le_rfl

end HeatSelection
