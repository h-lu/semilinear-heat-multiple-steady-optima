module

public import HeatProof.CalibratedTail

/-!
# Vanishing cost gradients on a calibrated prefix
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

theorem feedback_limit (hg : Allowed g) {Z : ℕ → Path g} {d : ℕ → ℝ}
    (hu : MemLp u 2 (dt 0 T)) (hZ : ∀ n, ContinuousOn (Z n) (Icc 0 T))
    (hδ : 0 < δ) (hd : Tendsto d atTop (𝓝 0))
    (he : ∀ n, δ * (∫ r, ‖controlGradient hg u (Z n) r‖^2 ∂dt 0 T) ≤ d n)
    (h : TendstoUniformlyOn Z p atTop (Icc 0 s))
    (hc : ContinuousOn p (Icc 0 s)) (hs : s ≤ T) :
    ∀ᵐ r ∂dt 0 s, u r = -cut (du_le_dx hg) (p r) := by
  let G := controlGradient hg u
  have hi n := gradient_mem hg hu (hZ n)
  have h₁ : TendstoUniformlyOn (fun n => G (Z n)) (G p) atTop (Icc 0 s) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn r hr
    have hh := hn r hr
    rw [dist_eq_norm] at hh
    rw [dist_eq_norm]
    unfold G controlGradient
    rw [add_sub_add_left_eq_sub,← map_sub]
    exact (norm_cut_le _ _).trans_lt hh
  have hn n := (hi n).mono_measure (dt_mono le_rfl hs)
  have hm := gradient_mem hg (hu.mono_measure (dt_mono le_rfl hs)) hc
  have h₂ := (((uniform_time_limit hn hm h₁).norm.pow 2).const_mul δ)
  have h₃ : δ * ‖hm.toLp _‖^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto h₂ hd
    refine Eventually.of_forall fun n => ?_
    simp only [norm_sq_toLp]
    exact (mul_le_mul_of_nonneg_left (integral_mono_measure (dt_mono le_rfl hs)
      (Eventually.of_forall fun _ => sq_nonneg _) (norm_sq_integrable (hi n))) hδ.le).trans (he n)
  have h₀ : hm.toLp _ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm ((mul_le_mul_iff_right₀ hδ).mp (h₃.trans_eq (mul_zero _).symm)) (sq_nonneg _)))
  have hh := hm.coeFn_toLp
  rw [h₀] at hh
  filter_upwards [hh,Lp.coeFn_zero (U g) 2 (dt 0 s)] with r hr hr'
  exact eq_neg_of_add_eq_zero_left (hr.symm.trans hr')

theorem ValueLimit.adjoint (hl : ValueLimit P W) (hp : Model P) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {T s : ℝ} {x : H g} {u : Input g} {y : Path g},
      BoundedBy x R → StateBound y T S → Calibrated P W T x u y → 0 < s → s < T →
      ∃ p, LocalAdjoint P s y p ∧ (∀ r ∈ Icc 0 s, BoundedBy (p r) A) ∧
        ∀ᵐ r ∂dt 0 s, u r = -cut (du_le_dx hp.geometry) (p r) := by
  obtain ⟨B,hB,hb⟩ := hl.input_bound hp hS
  obtain ⟨C,_,hc⟩ := hp.optimal_input_bound S
  obtain ⟨A,δ,ha,hδ,hd⟩ := hp.append_gradient hR (hB.trans (le_max_left B C))
  refine ⟨A,ha,?_⟩
  intro T s x u y hx hy h hs hs'
  have hu := hb hy h
  have h₁ := h.state.bounded hp hx.norm_le hx hR hu hB
  have h₂ (n : ℕ) : ∃ p, LocalAdjoint P T y p ∧ (∀ r ∈ Icc 0 T, BoundedBy (p r) A) ∧
      δ * (∫ r, ‖controlGradient hp.geometry u p r‖^2 ∂dt 0 T) ≤
        cost P T u y + value P n (y T) - value P (T+n) x := by
    obtain ⟨v,z,hz,he⟩ := hp.optimal_exists (Nat.cast_nonneg n) (y T)
    have hv := hc (hy T (right_mem_Icc.mpr h.state.1)) hz
    rw [← he]
    exact hd hx h.state hz.1 (hu.mono fun _ h' => le_max_of_le_left h')
      (hv.mono fun _ h' => le_max_of_le_right h')
  choose Z hZ hA he using h₂
  obtain ⟨p,hp',hb',σ,hσ,hu'⟩ := adjoint_subseq (Y := fun _ => y) hp hZ
    (fun _ => h₁) hA (fun _ _ => tendsto_const_nhds) hs hs'
  refine ⟨p,hp',hb',feedback_limit hp.geometry h.state.2.1
    (fun n => (hZ (σ n)).continuous h.state.1) hδ
    ((h.tail_gap hl).comp (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop))
    (fun n => he (σ n)) hu' (hp'.continuous hs.le) hs'.le⟩

end HeatSelection
