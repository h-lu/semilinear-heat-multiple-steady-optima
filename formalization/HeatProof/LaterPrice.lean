module

public import HeatProof.ApproachBounds

/-!
# Transport of equality along later points of near-arrivals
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


theorem ValueLimit.later_price (hl : ValueLimit P W) (hp : Model P) (hc : c ∈ critical P)
    (hy : ∀ n, Heat P (Durs n) x (V n) (Y n)) (hs : ∀ n, StateBound (Y n) (Durs n) S)
    (ht : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c))
    (hr : Tendsto r atTop (𝓝 0)) (he : ∀ n, defect P W (V n) (Y n) 0 (Durs n) ≤ r n)
    {k : ℕ → ℕ} {p : H g} (hk : Tendsto k atTop atTop) (hj : ∀ n : ℕ, (n:ℝ) ≤ Durs (k n))
    (hi : Tendsto (fun n => Y (k n) n) atTop (𝓝 p)) :
    (W p : EReal) = d P p c + (W c : EReal) := by
  have hh n := (hy (k n)).part hp.geometry (Nat.cast_nonneg n) (hj n) le_rfl
  refine hl.price_eq hp hc hh (fun n => (hs (k n)).part (Nat.cast_nonneg n) (hj n) le_rfl)
    hi ?_ (hr.comp hk) ?_
  · exact (ht.comp hk).congr fun n => (offset_end _ _ _).symm
  intro n
  rw [← defect_part]
  exact ((hy (k n)).defect_le hp hl (Nat.cast_nonneg _) (hj n) le_rfl le_rfl).trans (he _)

end HeatSelection
