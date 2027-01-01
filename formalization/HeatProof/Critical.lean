module

public import HeatProof.LoopBounds

/-!
# Closedness, compactness and long realizations of critical states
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

theorem Model.critical_iff (hp : Model P) :
    x ∈ critical P ↔ ∀ ε : ℝ, 0 < ε → ∃ L u y, 1 ≤ L ∧ Loop P L u y ∧
      excess P L u y ≤ ε ∧ dist (y 0) x < ε := by
  constructor
  · rintro ⟨L,t,u,y,h,hc,hx⟩ ε hε
    obtain ⟨j,hj,hd⟩ := ((hc.eventually_lt_const hε).and (Metric.tendsto_nhds.mp hx ε hε)).exists
    obtain ⟨hL,hy,ht⟩ := h j
    obtain ⟨v,z,hz,h0,he,_⟩ := hy.rotate hp ht
    exact ⟨_,_,_,hL,hz,by rw [excess,he];exact hj.le,by rw [h0];exact hd⟩
  · intro h
    choose L u y hL hy he hd using fun k => h _ (Interpolation.mesh_pos k)
    have hm : Tendsto Interpolation.mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨L,fun _ => 0,u,y,fun j => ⟨hL _,hy _,left_mem_Icc.mpr (hy j).1.le⟩,?_,?_⟩
    · exact squeeze_zero (fun j => (hy j).excess_nonneg hp) he hm
    · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
        (fun _ => dist_nonneg) (fun j => (hd j).le) hm)

theorem Model.critical_closed (hp : Model P) : IsClosed (critical P) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply hp.critical_iff.mpr
  intro ε hε
  obtain ⟨a,ha,h⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hε)
  obtain ⟨L,u,y,hL,hy,hc,hd⟩ := hp.critical_iff.mp ha _ (half_pos hε)
  exact ⟨_,_,_,hL,hy,hc.trans (half_le_self hε.le),
    (dist_triangle_right (y 0) x a).trans_lt ((add_lt_add hd h).trans_eq (add_halves ε))⟩

theorem Model.critical_compact (hp : Model P) : IsCompact (critical P) := by
  obtain ⟨K,hK,h⟩ := hp.loop_compact
  refine hK.of_isClosed_subset hp.critical_closed ?_
  rintro x ⟨L,t,u,y,hy,hc,hx⟩
  apply hK.isClosed.mem_of_tendsto hx
  filter_upwards [hc.eventually_lt_const one_pos] with n hn
  exact h (hy n).1 (hy n).2.1 hn.le (hy n).2.2

theorem Model.long_loop (hp : Model P) (hx : x ∈ critical P) (D : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L u y, max 1 D ≤ L ∧ Loop P L u y ∧ excess P L u y ≤ ε ∧ dist (y 0) x < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 D)
  have hn' : 1 ≤ (n:ℝ) := le_trans (le_max_left _ _) hn.le
  have hp' : (0:ℝ) < n := lt_of_lt_of_le one_pos hn'
  obtain ⟨L,u,y,hL,hy,hc,hd⟩ := hp.critical_iff.mp hx _ (div_pos hε hp')
  obtain ⟨v,z,hz,h0,hJ,_⟩ := hy.copies hp (Nat.cast_pos.mp hp')
  refine ⟨_,_,_,hn.le.trans (le_mul_of_one_le_right hp'.le hL),hz,?_,?_⟩
  · rw [excess,hJ]
    unfold excess at hc
    linarith only [(le_div_iff₀' hp').mp hc]
  · rw [h0]
    exact hd.trans_le (div_le_self hε.le hn')

end HeatSelection
