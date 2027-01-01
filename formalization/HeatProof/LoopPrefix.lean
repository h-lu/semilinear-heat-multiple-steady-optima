module

public import HeatProof.WellRate

/-!
# Concatenation at a periodic trace and exact feedback on the optimal suffix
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

variable {N μ ε η : ℝ} {w h : Path g}

theorem Loop.balance_initial (hy : Loop P L u y) (hp : Model P)
    (hz : Heat P T (y 0) v z) (ht : 0 < T) : Balance P 0 T z (force hp.geometry v) := by
  have he : Heat P T (y L) v z := by rwa [hy.2.2]
  have hi := (hy.2.1.join he hp).balance hp.geometry (s := L+0) (by simpa using hy.1)
    (show L+0 < L+T from add_lt_add_right ht _) le_rfl
  exact (Balance.translate (a := L) hi).congr (join_right he.2.2.2.1.symm ht.le)
    ((join_right_ae (a := L) (b := T) (v := u) (w := v)).fun_comp (inject hp.geometry)) ht.le

theorem Backward.after_join (hb : Backward hp (L+T) (joinAt L y z) p q l)
    (hL : 0 ≤ L) (ht : 0 ≤ T) (he : y L = z 0) :
    Backward hp T z (offset L p) (offset L q) (offset L l) := by
  refine ⟨hb.terminal,(hb.derivatives.restrict
    (show 0 ≤ L+0 by simpa) le_rfl).translate,?_⟩
  have h := hb.equation
  have h' := ae_mono (dt_mono (show 0 ≤ L+0 by simpa) le_rfl) h
  filter_upwards [(dt_offset L 0 T).quasiMeasurePreserving.ae h',dt_ae_closed 0 T] with r hr hr'
  have hh : joinAt L y z (L+r) = z r := join_right he ht hr'
  rw [hh] at hr
  exact hr

theorem Backward.join_feedback (hb : Backward hp (L+T) (joinAt L y z) p q l)
    (hL : 0 ≤ L) (hz : Optimal P T (y L) v z) (hx : BoundedBy (y L) R) (hR : 0 ≤ R)
    (hA : ∀ r ∈ Icc 0 (L+T), BoundedBy (p r) A) (ha : 0 ≤ A)
    (u : Input g) :
    ∀ᵐ r ∂dt L (L+T), controlGradient hp.geometry (joinAt L u v) p r = 0 := by
  have ht := hz.1.1
  have h := hz.stationary (hb.after_join hL ht hz.1.2.2.2.1.symm) hx hR
    (fun r hr => hA (L+r) ⟨add_nonneg hL hr.1,add_le_add_right hr.2 L⟩) ha
  have hm := dt_offset L 0 T
  rw [add_zero] at hm
  have hf : MeasurableEmbedding (fun r : ℝ => L+r) :=
    (MeasurableEquiv.addLeft L).measurableEmbedding
  rw [← hm.map_eq,hf.ae_map_iff]
  filter_upwards [h,join_right_ae (a := L) (b := T) (v := u) (w := v)] with r hr hu
  change joinAt L u v (L+r) + cut (du_le_dx hp.geometry) (p (L+r)) = 0
  rw [show joinAt L u v (L+r) = v r from hu,hr]
  exact neg_add_cancel _

theorem Loop.value_gap (hy : Loop P L u y) (hl : ValueLimit P W) :
    Tendsto (fun T => cost P L u y + value P T (y L) - value P (L+T) (y 0))
      atTop (𝓝 (excess P L u y)) := by
  have ht : Tendsto (fun t : ℝ => L+t) atTop atTop :=
    tendsto_atTop_add_const_left _ L tendsto_id
  rw [hy.2.2]
  have hc := ((hl.point (y 0)).sub ((hl.point (y 0)).comp ht)).const_add (excess P L u y)
  rw [sub_self,add_zero] at hc
  apply hc.congr
  intro t
  simp only [Function.comp_apply,reduced,excess]
  ring

end HeatSelection
