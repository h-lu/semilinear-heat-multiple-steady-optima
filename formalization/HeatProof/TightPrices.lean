module

public import HeatProof.CalibratedDestination

/-!
# Identifying directed prices from vanishing defects and calibrated rays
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


theorem ValueLimit.price_le (hl : ValueLimit P W) (hp : Model P) (x : H g)
    (hc : c ∈ critical P) : (W x : EReal) ≤ d P x c + (W c : EReal) := by
  rw [← hl.exit hp hc]
  exact hl.lower hp x hc

theorem ValueLimit.price_eq (hl : ValueLimit P W) (hp : Model P) (hc : c ∈ critical P)
    (hy : ∀ n, Heat P (Durs n) (X n) (V n) (Y n))
    (hs : ∀ n, StateBound (Y n) (Durs n) S)
    (ha : Tendsto X atTop (𝓝 x)) (hb : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c))
    (hr : Tendsto r atTop (𝓝 0))
    (he : ∀ n, defect P W (V n) (Y n) 0 (Durs n) ≤ r n) :
    (W x : EReal) = d P x c + (W c : EReal) := by
  choose Z hZ _ using fun n => hp.heat_exists (hy n).1 x (hy n).2.1
  obtain ⟨hj,hk⟩ := Heat.replay_limit hp hy hs hZ ha tendsto_const_nhds hb
  have hm := hk.add (hl.excess_limit hp hy ha hb hr he)
  simp only [sub_add_cancel,zero_add] at hm
  have hd := price_upper hZ hj hm (Eventually.of_forall fun _ => le_rfl)
  refine le_antisymm (hl.price_le hp x hc) ((add_le_add_left hd (W c : EReal)).trans_eq ?_)
  rw [← EReal.coe_add,sub_add_cancel]

theorem ValueLimit.ray_price (hl : ValueLimit P W) (hp : Model P) (hc : c ∈ critical P)
    (hy : ∀ t, 0 ≤ t → Calibrated P W t x u y) (ht : Tendsto y atTop (𝓝 c)) :
    d P x c = ((W x-W c : ℝ):EReal) ∧ Tendsto (fun t => excess P t u y) atTop (𝓝 (W x-W c)) := by
  have hq : Tendsto (fun t => excess P t u y) atTop (𝓝 (W x-W c)) := by
    apply ((tendsto_const_nhds (x := W x)).sub (((hl.continuous hp).tendsto _).comp ht)).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    exact (eq_sub_of_add_eq (hy t h).equality).symm
  refine ⟨le_antisymm ?_ ?_,hq⟩
  · exact price_upper (V := fun _ => u) (Y := fun _ => y) (Durs := fun n => n)
      (fun n => (hy _ (Nat.cast_nonneg n)).state) (ht.comp tendsto_natCast_atTop_atTop)
      (hq.comp tendsto_natCast_atTop_atTop) (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨a,ha⟩ := hp.price_finite hc x
  have hh := hl.price_le hp x hc
  rw [ha,← EReal.coe_add,EReal.coe_le_coe_iff] at hh
  rw [ha,EReal.coe_le_coe_iff]
  exact sub_le_iff_le_add.mpr hh

end HeatSelection
