module

public import HeatProof.InputRate

/-!
# Spatial smoothing on sliding windows and uniform state estimates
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

theorem growth_integral {k B : ℝ} (hk : 0 < k) (ht : 0 ≤ T) :
    (∫ r, Real.exp (k*r)*(B/k) ∂dt 0 T) =
      Real.exp (k*T)*(B/k^2) - B/k^2 := by
  have hd (r : ℝ) : HasDerivAt (fun s => Real.exp (k*s)*(B/k^2)) (Real.exp (k*r)*(B/k)) r := by
    convert (((hasDerivAt_id' r).const_mul k).exp.mul_const (B/k^2)) using 1
    field_simp
  rw [dt_integral ht,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((show Continuous (fun r => Real.exp (k*r)*(B/k)) by fun_prop).intervalIntegrable _ _)]
  simp

theorem Heat.norm_bound (hy : Heat P T x u y) (hp : Model P)
    (hx : ‖x‖ ≤ R) (hm : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) :
    StateBound y T (Real.sqrt (R^2 + M^2/gap g^2)) := by
  intro t ht
  have hg := gap_pos hp.geometry
  have hw := hy.stability ((Steady.zero hp).heat hp.geometry hy.1) hp ht
  simp only [sub_zero] at hw
  have h₁ := (norm_sq_integrable hy.2.1).mono_measure (dt_mono le_rfl ht.2)
  have hi : (∫ r, Real.exp (gap g*r)*(‖u r‖^2/gap g) ∂dt 0 t) ≤
      ∫ r, Real.exp (gap g*r)*(M^2/gap g) ∂dt 0 t := by
    apply integral_mono_ae (weighted_integrable _ (h₁.div_const _))
      (weighted_integrable _ (integrable_const _))
    filter_upwards [ae_mono (dt_mono le_rfl ht.2) hm] with r hr
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) hg.le) (Real.exp_pos _).le
  rw [growth_integral hg ht.1] at hi
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ (Real.exp_pos (gap g*t))
  have he : 1 ≤ Real.exp (gap g*t) := Real.one_le_exp_iff.mpr (mul_nonneg hg.le ht.1)
  linarith only [hw,hi,pow_le_pow_left₀ (norm_nonneg _) hx 2,
    le_mul_of_one_le_left (sq_nonneg R) he,show 0 ≤ M^2/gap g^2 by positivity]

theorem BoundedBy.mono (h : BoundedBy x R) (hr : R ≤ S) : BoundedBy x S :=
  Eventually.mono h fun _ h' => h'.trans hr

theorem Heat.after_one (hy : Heat P T x u y) (hp : Model P) (hs : StateBound y T S)
    (hm : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) (hM : 0 ≤ M) (ht : t ∈ Icc 1 T) :
    BoundedBy (y t) (smoothSize g S M) := by
  have ha := sub_nonneg.mpr ht.1
  have hb := sub_le_self t zero_le_one
  have hz := hy.part hp.geometry ha hb ht.2
  have hw : ∀ᵐ r ∂dt 0 (t-(t-1)), ‖offset (t-1) u r‖ ≤ M :=
    (dt_offset_zero (t-1) t).quasiMeasurePreserving.ae (ae_mono (dt_mono ha ht.2) hm)
  rw [sub_sub_cancel] at hz hw
  simpa only [offset,sub_add_cancel] using hz.unit_bound hp (hs _ ⟨ha,hb.trans ht.2⟩) hw hM

def stateCap (g : Geometry) (R S M : ℝ) :=
  max (R + 10*M*nashFactor g) (smoothSize g (Real.sqrt (S^2 + M^2/gap g^2)) M)

theorem Heat.bounded (hy : Heat P T x u y) (hp : Model P) (hx : ‖x‖ ≤ S)
    (hr : BoundedBy x R) (hR : 0 ≤ R) (hm : ∀ᵐ r ∂dt 0 T, ‖u r‖ ≤ M) (hM : 0 ≤ M) :
    ∀ t ∈ Icc 0 T, BoundedBy (y t) (stateCap g R S M) := by
  intro t ht
  rcases le_total t 1 with h|h
  · have hh := hy.restrict hp.geometry ht.1 ht.2
    exact (hh.short_bound hp h hR hr (ae_mono (dt_mono le_rfl ht.2) hm) hM).mono
      (le_max_left _ _)
  exact (hy.after_one hp (hy.norm_bound hp hx hm) hm hM ⟨h,ht.2⟩).mono (le_max_right _ _)

theorem Model.optimal_smooth (hp : Model P) (R : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ {T : ℝ} {x : H g} {u : Input g} {y : Path g},
      ‖x‖ ≤ R → Optimal P T x u y → ∀ t ∈ Icc 1 T, BoundedBy (y t) S := by
  obtain ⟨M,hM,hm⟩ := hp.optimal_input_bound R
  obtain ⟨C,hC,hc⟩ := hp.optimal_bound R
  refine ⟨smoothSize g C M,mul_nonneg (nashFactor_pos g).le (by positivity),?_⟩
  exact fun hx hy _ ht => hy.1.after_one hp (hc hx hy) (hm hx hy) hM ht

end HeatSelection
