module

public import HeatProof.Calibration

/-!
# Appending long optimal tails and restricting the control gradient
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

theorem join_input_le (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : ∀ᵐ r ∂dt 0 s, ‖u r‖ ≤ M) (hv : ∀ᵐ r ∂dt 0 t, ‖v r‖ ≤ M) :
    ∀ᵐ r ∂dt 0 (s+t), ‖joinAt s u v r‖ ≤ M := by
  have he : dt 0 (s+t) ≤ dt 0 s + dt s (s+t) := by
    unfold dt
    rw [← Icc_union_Icc_eq_Icc hs (le_add_of_nonneg_right ht)]
    exact Measure.restrict_union_le _ _
  refine ae_mono he (ae_add_measure_iff.mpr ⟨?_,?_⟩)
  · filter_upwards [hu,dt_ae_closed 0 s] with r hr hr'
    rwa [join_left hr']
  have hm := dt_offset s 0 t
  rw [add_zero] at hm
  have hf : MeasurableEmbedding (fun r : ℝ => s+r) := (MeasurableEquiv.addLeft s).measurableEmbedding
  rw [← hm.map_eq,hf.ae_map_iff]
  filter_upwards [hv,dt_ae 0 t] with r hr hr'
  simpa only [joinAt,ite_eq_right (not_le.mpr (lt_add_of_pos_right s hr'.1)),add_sub_cancel_left]

theorem Calibrated.tail_gap (h : Calibrated P W T x u y) (hl : ValueLimit P W) :
    Tendsto (fun t => cost P T u y + value P t (y T) - value P (T+t) x)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => T+t) atTop atTop :=
    tendsto_atTop_add_const_left _ T tendsto_id
  have hc := ((hl.point (y T)).const_add (excess P T u y)).sub ((hl.point x).comp ht)
  rw [h.equality,sub_self] at hc
  apply hc.congr
  intro t
  simp only [Function.comp_apply,reduced,excess]
  ring

theorem grad_restrict (hg : Allowed g) (ht : 0 ≤ t)
    (hu : MemLp (joinAt s u v) 2 (dt 0 (s+t))) (hc : ContinuousOn p (Icc 0 (s+t))) :
    (∫ r, ‖controlGradient hg u p r‖^2 ∂dt 0 s) ≤
      ∫ r, ‖controlGradient hg (joinAt s u v) p r‖^2 ∂dt 0 (s+t) := by
  refine le_trans (le_of_eq ?_) (integral_mono_measure
    (dt_mono le_rfl (le_add_of_nonneg_right ht)) (Eventually.of_forall fun _ => sq_nonneg _)
    (norm_sq_integrable (gradient_mem hg hu hc)))
  apply integral_congr_ae
  filter_upwards [dt_ae_closed 0 s] with r hr
  rw [controlGradient,controlGradient,join_left hr]

theorem Model.append_gradient (hp : Model P) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ A δ : ℝ, 0 ≤ A ∧ 0 < δ ∧
    ∀ {T t : ℝ} {x : H g} {u v : Input g} {y z : Path g},
      BoundedBy x R → Heat P T x u y → Heat P t (y T) v z →
      (∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) → (∀ᵐ r ∂dt 0 t, ‖v r‖ ≤ M) →
      ∃ p, LocalAdjoint P T y p ∧ (∀ r ∈ Icc 0 T, BoundedBy (p r) A) ∧
        δ * (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) ≤
          cost P T u y + cost P t v z - value P (T+t) x := by
  let D := stateCap g R (R*‖ones g‖) M
  obtain ⟨A,N,ha,_,hb⟩ := hp.backward D
  obtain ⟨δ,hδ,hd⟩ := hp.gradient_bound (S := D) hR hM ha
  refine ⟨A,δ,ha,hδ,?_⟩
  intro T t x u v y z hx hy hz hu hv
  have h := hy.join hz hp
  have hi := join_input_le hy.1 hz.1 hu hv
  have hs := h.bounded hp hx.norm_le hx hR hi hM
  obtain ⟨p,q,l,he,hA,_⟩ := hb h.1 h.2.2.1 hs
  have hh : LocalAdjoint P (T+t) (joinAt T y z) p := ⟨q,l,he.derivatives,he.equation⟩
  have ht := le_add_of_nonneg_right (a := T) hz.1
  refine ⟨p,hh.restrict ht join_left,fun r hr => hA _ (Icc_subset_Icc le_rfl ht hr),?_⟩
  rw [← hy.join_cost hz hp]
  exact (mul_le_mul_of_nonneg_left (grad_restrict hp.geometry hz.1 h.2.1
    (hh.continuous h.1)) hδ.le).trans (hd hx h hi hs he hA)

end HeatSelection
