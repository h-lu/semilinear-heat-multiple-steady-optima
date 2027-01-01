module

public import HeatProof.Away

/-!
# Uniform compact range over all phases of low-excess periods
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

theorem Loop.phase (hy : Loop P L u y) (hp : Model P) (hL : 1 ≤ L)
    (he : excess P L u y ≤ 1) :
    ∃ t ∈ Icc 0 L, ‖y t‖ ≤ Real.sqrt (2*(rho P + 1) / gap g ^ 2) := by
  have hi := hy.gain ((Steady.zero hp).loop hp.geometry hy.1) hp
  simp only [sub_zero] at hi
  have h := hi.trans (hy.2.1.effort_le hp)
  have hg := pow_pos (gap_pos hp.geometry) 2
  have hr := hp.rho_nonneg
  refine hy.2.1.small_phase le_rfl hy.1 le_rfl (Real.sqrt_nonneg _) ?_
  rw [sub_zero,Real.sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀' hg]
  unfold excess at he
  linarith only [h,he,hL]

theorem Model.loop_initial_bound (hp : Model P) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {L : ℝ} {u : Input g} {y : Path g}, 1 ≤ L →
      Loop P L u y → excess P L u y ≤ 1 → ‖y 0‖ ≤ R := by
  let B := Real.sqrt (2*(rho P + 1) / gap g ^ 2)
  obtain ⟨C,_,hC⟩ := hp.error_bound B 1
  obtain ⟨S,hS,_,hs⟩ := hp.bounded_states B C
  refine ⟨S,zero_le_one.trans hS,fun {L u y} hL hy he => ?_⟩
  obtain ⟨t,ht,hx⟩ := hy.phase hp hL he
  obtain ⟨v,z,hz,h0,hc,_,h'⟩ := hy.rotate hp ht
  have hz' : ‖z 0‖ ≤ B := by rw [h0];exact hx
  have h : excess P L v z ≤ 1 := by rwa [excess,hc]
  have hs' := hs hz' hz.2.1 (hC hz' hz.2.1 h)
  have hi := h' (left_mem_Icc.mpr ht.1)
  rw [offset_zero] at hi
  rw [← hi]
  exact hs' _ ⟨sub_nonneg.mpr ht.2,sub_le_self L ht.1⟩

theorem Model.loop_compact (hp : Model P) :
    ∃ K : Set (H g), IsCompact K ∧ ∀ {L : ℝ} {u : Input g} {y : Path g}, 1 ≤ L →
      Loop P L u y → excess P L u y ≤ 1 → MapsTo y (Icc 0 L) K := by
  obtain ⟨R,_,hR⟩ := hp.loop_initial_bound
  obtain ⟨C,_,hC⟩ := hp.error_bound R 1
  obtain ⟨K,hK,hk⟩ := hp.cut_compact R C one_pos
  refine ⟨K,hK,fun {L u y} hL hy he t ht => ?_⟩
  obtain ⟨v,z,hz,h0,hc,_⟩ := hy.rotate hp ht
  have h : excess P L v z ≤ 1 := by rwa [excess,hc]
  have hx := hR hL hz h
  rw [← h0,← hz.2.2]
  exact hk hx hz.2.1 (hC hx hz.2.1 h) L (right_mem_Icc.mpr hL)

theorem Model.low_loop_bound (hp : Model P) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {L : ℝ} {u : Input g} {y : Path g}, 1 ≤ L →
      Loop P L u y → excess P L u y ≤ 1 → StateBound y L S := by
  obtain ⟨R,hR,hr⟩ := hp.loop_initial_bound
  refine ⟨R,hR,fun hL hy he t ht => ?_⟩
  obtain ⟨v,z,hz,h0,hc,_⟩ := hy.rotate hp ht
  rw [← h0]
  exact hr hL hz (by rwa [excess,hc])

end HeatSelection
