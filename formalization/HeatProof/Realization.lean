module

public import HeatProof.CalibratedLimit

/-!
# Realizing the endpoint after a positive history by finite global minimizers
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

theorem Calibrated.realize (h : Calibrated P W T x u y) (hp : Model P) (hl : ValueLimit P W)
    (hx : BoundedBy x R) (hR : 0 ≤ R) (hs : 0 < s) (hs' : s < T) :
    ∃ (D : ℕ → ℝ) (V : ℕ → Input g) (Y : ℕ → Path g), Tendsto D atTop atTop ∧
      (∀ n, T-s ≤ D n ∧ Optimal P (D n) (y s) (V n) (Y n)) ∧
      Tendsto (fun n => Y n (T-s)) atTop (𝓝 (y T)) := by
  obtain ⟨v,z,hz,D,V,Y,hd,ho,hu⟩ := hl.optimal_subseq hp (sub_nonneg.mpr hs'.le) (y s)
  have h₁ := (h.restrict hp hl hs.le hs'.le).join hp hz
  rw [add_sub_cancel] at h₁
  have h₂ : EqOn y (joinAt s y z) (Ioo s T) :=
    fun _ hr => h.unique_after h₁ hp hl hx hR hs hr.1 hr.2 join_left_ae.symm
  have hi := Icc_subset_Icc hs.le (le_refl T)
  have h₃ : EqOn y (joinAt s y z) (Icc s T) := by
    have ha := h.state.2.2.1.mono hi
    have hb := h₁.state.2.2.1.mono hi
    rw [← closure_Ioo hs'.ne] at ha hb ⊢
    exact h₂.of_subset_closure ha hb subset_closure Subset.rfl
  refine ⟨D,V,Y,hd,ho,?_⟩
  rw [h₃ (right_mem_Icc.mpr hs'.le),joinAt,ite_eq_right hs'.not_ge]
  exact hu.tendsto_at (right_mem_Icc.mpr (sub_nonneg.mpr hs'.le))

theorem InteriorDistance.calibrated (hi : InteriorDistance P) (hp : Model P)
    (hl : ValueLimit P W) (hS : 0 ≤ S) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 2 < L ∧ ∀ ⦃T : ℝ⦄ ⦃x : H g⦄ ⦃u : Input g⦄ ⦃y : Path g⦄,
      StateBound y T S → Calibrated P W T x u y → L ≤ T →
        Metric.infDist (y T) (wells P) < η := by
  obtain ⟨M,hM,hm⟩ := hl.input_bound hp hS
  have hr : 0 ≤ smoothSize g S M := mul_nonneg (nashFactor_pos g).le (by positivity)
  obtain ⟨L,hL,hh⟩ := hi _ hr (η/2) (half_pos hη)
  refine ⟨2+L,lt_add_of_pos_right _ hL,?_⟩
  intro T x u y hs h ht
  have ht₁ : 1 ≤ T := by linarith
  have hb (r) (hr : r ∈ Icc 1 T) := h.state.after_one hp hs (hm hs h) hM hr
  obtain ⟨D,V,Y,hd,ho,hu⟩ := (h.part hp hl zero_le_one ht₁ le_rfl).realize hp hl
    (hb 1 ⟨le_rfl,ht₁⟩) hr one_pos (by linarith)
  rw [offset_end] at hu
  refine lt_of_le_of_lt (b := η/2) (le_of_tendsto
    ((Metric.continuous_infDist_pt (wells P)).continuousAt.tendsto.comp hu) ?_) (half_lt_self hη)
  filter_upwards [hd.eventually (eventually_ge_atTop (T-1-1+L))] with n hn
  exact (hh (D n) (by linarith) _ (hb (1+1) ⟨by norm_num,by linarith⟩) _ _ (ho n).2
    (T-1-1) ⟨by linarith,(ho n).1⟩ (le_min (by linarith) (by linarith))).le

end HeatSelection
