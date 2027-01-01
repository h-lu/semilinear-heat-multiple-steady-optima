module

public import HeatProof.Realization

/-!
# Uniform proximity after long histories with small total defect
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z p q l : Path g} {u v : Input g}
    {S R D E M L K A C δ : ℝ} {hp : Model P} {W : H g → ℝ}

theorem Heat.window_ending (h : Heat P T x u y) (hp : Model P) (hl : ValueLimit P W)
    (hL : 0 ≤ L) (ht : L ≤ t) (ht' : t ≤ T) :
    Heat P L (y (t-L)) (offset (t-L) u) (offset (t-L) y) ∧
    offset (t-L) y L = y t ∧ cost P L (offset (t-L) u) (offset (t-L) y) = action P u y (t-L) t ∧
    defect P W (offset (t-L) u) (offset (t-L) y) 0 L ≤ defect P W u y 0 T := by
  have ha := sub_nonneg.mpr ht
  have hb := sub_le_self t hL
  have hi := h.part hp.geometry ha hb ht'
  have hc := part_cost P u y (t-L) t
  have he := h.defect_le hp hl ha hb ht' le_rfl
  rw [defect_part] at he
  rw [sub_sub_cancel] at hi hc he
  exact ⟨hi,by simp [offset],hc,he⟩

theorem InteriorDistance.defect_tube (hi : InteriorDistance P) (hp : Model P)
    (hl : ValueLimit P W) (R E : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y : Path g⦄,
      ‖x‖ ≤ R → Heat P T x u y → cost P T u y - value P T x ≤ E →
      defect P W u y 0 T ≤ δ → ∀ t ∈ Icc L T, Metric.infDist (y t) (wells P) < η := by
  obtain ⟨S,hS,_,hs⟩ := hp.bounded_states R E
  obtain ⟨L,hL,h⟩ := hi.calibrated hp hl (zero_le_one.trans hS) hη
  have h₀ : 0 ≤ L := zero_le_two.trans hL.le
  obtain ⟨K,hK,hk⟩ := hp.cut_compact R E one_pos
  obtain ⟨C,_,hc⟩ := hp.bounded_actions R E
  suffices hh : ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y : Path g⦄,
      ‖x‖ ≤ R → Heat P T x u y → cost P T u y - value P T x ≤ E →
      defect P W u y 0 T ≤ δ → ∀ t ∈ Icc (L+1) T, Metric.infDist (y t) (wells P) < η by
    obtain ⟨δ,hδ,hh⟩ := hh
    exact ⟨L+1,δ,by positivity,hδ,hh⟩
  by_contra! hn
  choose D X V Y hx hy he hd r hr hf using fun n => hn _ (Interpolation.mesh_pos n)
  let a n := r n - L
  have ha n : 1 ≤ a n := by unfold a;linarith only [(hr n).1]
  have hb n : a n ≤ r n := sub_le_self _ h₀
  have h₁ n := (hy n).window_ending hp hl h₀ (by linarith only [(hr n).1] : L ≤ r n) (hr n).2
  have h₂ n := hk (hx n) (hy n) (he n) (a n) ⟨ha n,(hb n).trans (hr n).2⟩
  obtain ⟨x,_,σ,hσ,hx'⟩ := hK.tendsto_subseq (x := fun n => Y n (a n)) h₂
  have h₃ n : cost P L (offset (a n) (V n)) (offset (a n) (Y n)) ≤
      C+L*running P 0 0 := by
    rw [(h₁ n).2.2.1]
    simpa only [a,sub_sub_cancel] using hc (hx n) (hy n) (he n) (zero_le_one.trans (ha n))
      (hb n) (hr n).2
  let Z n := offset (a (σ n)) (Y (σ n))
  obtain ⟨u,y,hy',τ,hτ,hu⟩ := hl.calibrated_subseq hp (Y := Z)
    (X := fun n => Y (σ n) (a (σ n))) (V := fun n => offset (a (σ n)) (V (σ n)))
    (fun n => (h₁ (σ n)).1) hx' (fun n => h₃ _) (Interpolation.mesh_tendsto.comp hσ.tendsto_atTop)
    (fun n => (h₁ (σ n)).2.2.2.trans (hd _))
  have hs' : StateBound y L S := by
    intro t ht
    apply le_of_tendsto (hu.tendsto_at ht).norm
    refine Eventually.of_forall fun n => ?_
    let j := σ (τ n)
    apply hs (hx j) (hy j) (he j) (a j + t)
    exact ⟨add_nonneg (zero_le_one.trans (ha j)) ht.1,
      (add_le_add_right ht.2 _).trans (by simpa only [a,sub_add_cancel] using (hr j).2)⟩
  have hh := h hs' hy' le_rfl
  refine hh.not_ge (ge_of_tendsto
    ((Metric.continuous_infDist_pt (wells P)).continuousAt.tendsto.comp
      (hu.tendsto_at (right_mem_Icc.mpr h₀))) ?_)
  refine Eventually.of_forall fun n => ?_
  simpa only [Function.comp_apply,Z,a,offset,sub_add_cancel] using hf (σ (τ n))

end HeatSelection
