module

public import HeatProof.Directed

/-!
# Replaying long critical segments with vanishing mismatch
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}
variable {V : ℕ → Input g} {Y : ℕ → Path g} {X : ℕ → H g} {Durs q : ℕ → ℝ}

theorem Heat.replay_limit (hp : Model P)
    (hy : ∀ n, Heat P (Durs n) (X n) (V n) (Y n))
    (hs : ∀ n, StateBound (Y n) (Durs n) S)
    {X' : ℕ → H g} {Z : ℕ → Path g} (hz : ∀ n, Heat P (Durs n) (X' n) (V n) (Z n))
    (h : Tendsto X atTop (𝓝 x)) (h' : Tendsto X' atTop (𝓝 x))
    (hc : Tendsto (fun n => Y n (Durs n)) atTop (𝓝 c)) :
    Tendsto (fun n => Z n (Durs n)) atTop (𝓝 c) ∧
    Tendsto (fun n => excess P (Durs n) (V n) (Z n) - excess P (Durs n) (V n) (Y n))
      atTop (𝓝 0) := by
  have hd := h.dist h'
  rw [dist_self] at hd
  refine ⟨hc.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (hy n).nonexpansive (hz n) hp (right_mem_Icc.mpr (hy n).1)) hd),?_⟩
  have hl := hd.const_mul (P.β / gap g * (S + ‖target hp‖ + 1))
  rw [mul_zero] at hl
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [hd.eventually_lt_const one_pos] with n hn
  simp only [excess,sub_sub_sub_cancel_right]
  rw [abs_sub_comm]
  exact (hy n).replay (hz n) hp (hs n) hn.le

theorem Model.critical_return (hp : Model P) (hx : x ∈ critical P) :
    ∃ (L : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g),
      Tendsto L atTop atTop ∧ (∀ n, Heat P (L n) x (V n) (Y n)) ∧
      Tendsto (fun n => excess P (L n) (V n) (Y n)) atTop (𝓝 0) ∧
      Tendsto (fun n => Y n (L n)) atTop (𝓝 x) := by
  obtain ⟨L,V,Y,ht,hL,he,h⟩ := hp.critical_sequence hx
  obtain ⟨S,_,hs⟩ := hp.low_loop_bound
  choose Z hz _ using fun n => hp.heat_exists (hL n).2.1.1.le x (hL n).2.1.2.1.2.1
  have h' : Tendsto (fun n => Y n (L n)) atTop (𝓝 x) := h.congr fun n => (hL n).2.1.2.2.symm
  obtain ⟨hc,hc'⟩ := Heat.replay_limit (X := fun n => Y n 0) (V := V) (Y := Y) (Durs := L)
    hp (fun n => (hL n).2.1.2.1) (fun n => hs (hL n).1 (hL n).2.1 (hL n).2.2)
    hz h tendsto_const_nhds h'
  refine ⟨L,V,Z,ht,hz,?_,hc⟩
  simpa only [sub_add_cancel,add_zero] using hc'.add he

theorem Heat.join_excess (hy : Heat P a x u y) (hz : Heat P b (y a) v z) (hp : Model P) :
    excess P (a+b) (joinAt a u v) (joinAt a y z) = excess P a u y + excess P b v z := by
  rw [excess,hy.join_cost hz hp,excess,excess]
  ring

theorem Heat.join_reduced (hy : Heat P T x u y) (hp : Model P) (ht : 0 ≤ t) :
    reduced P (T+t) x ≤ excess P T u y + reduced P t (y T) := by
  unfold reduced excess
  linarith only [hy.join_value hp ht]

theorem Model.reduced_move (hp : Model P) (hx : Tendsto X atTop (𝓝 x))
    (ht : ∀ᶠ n in atTop, 0 ≤ Durs n) :
    Tendsto (fun n => dist (reduced P (Durs n) x) (reduced P (Durs n) (X n))) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hx.norm.bddAbove_range
  have hr : ‖x‖ ≤ R := le_of_tendsto hx.norm (Eventually.of_forall fun n => hR (mem_range_self n))
  obtain ⟨K,_,hl⟩ := hp.reduced_lipschitz R ((norm_nonneg _).trans hr)
  have hd := ((tendsto_const_nhds (x := x)).dist hx).const_mul K
  rw [dist_self,mul_zero] at hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [ht] with n hn
  rw [Real.dist_eq]
  exact hl hn hr (hR (mem_range_self n))

end HeatSelection
