module

public import HeatProof.Lag

/-!
# Continuity in the spatial essential supremum, including a zero endpoint
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {s t a b T k : ℝ} {x c : H g} {y z v h W F : Path g} {u : Input g}

variable {p q w : Path g} {R K A : ℝ}
variable {M δ : ℝ}

/-- Continuity measured by the essential supremum of differences. -/
def SupContinuous (y : Path g) (T : ℝ) :=
  ∀ s ∈ Icc 0 T, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ t in 𝓝[Icc 0 T] s, BoundedBy (y t-y s) ε

theorem lag_ae {Q : ℝ → Prop} (hh : ∀ᵐ r ∂dt 0 T, Q r)
    (hs : δ ≤ s) (ht : s ≤ T) :
    ∀ᵐ r ∂dt 0 δ, Q (s-δ+r) :=
  (dt_offset _ _ _).quasiMeasurePreserving.ae (ae_mono
    (dt_mono (by linarith only [hs] : 0 ≤ s-δ+0) (by linarith only [ht] : s-δ+δ ≤ T)) hh)

theorem LinearHeat.lag (hy : LinearHeat T x W y) (hδ : 0 ≤ δ) (hs : δ ≤ s) (ht : s ≤ T) :
    LinearHeat δ (y (s-δ)) (offset (s-δ) W) (offset (s-δ) y) := by
  simpa only [sub_sub_cancel] using hy.part (sub_nonneg.mpr hs) (sub_le_self s hδ) ht

theorem LinearHeat.difference_at (hy : LinearHeat T x W y) (hg : Allowed g)
    (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hd : δ ≤ 1)
    (hs : s ∈ Icc δ T) (ht : t ∈ Icc δ T) :
    BoundedBy (y t-y s)
      (nashFactor g * fourth δ * (‖y (t-δ)-y (s-δ)‖/δ+10*(2*M))) := by
  have hh := (hy.lag hδ.le ht.1 ht.2).sub (hy.lag hδ.le hs.1 hs.2)
  have h := hh.lag_bound hg hδ hd (M := 2*M) (by
    filter_upwards [lag_ae hm ht.1 ht.2,lag_ae hm hs.1 hs.2] with r h₁ h₂
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) (by positivity)
  simpa only [Pi.sub_apply,offset,sub_add_cancel] using h

theorem LinearHeat.sup_continuous (hy : LinearHeat T 0 W y) (hg : Allowed g)
    (hm : ∀ᵐ r ∂dt 0 T, ‖W r‖ ≤ M) (hM : 0 ≤ M) :
    SupContinuous y T := by
  intro s hs ε he
  have hl (A : ℝ) : Tendsto (fun r => nashFactor g * fourth r * (10*A)) (𝓝 0) (𝓝 0) := by
    simpa only [show fourth 0 = 0 by simp [fourth],mul_zero,zero_mul] using
      (((fourth_continuous.tendsto 0).const_mul (nashFactor g)).mul_const (10*A))
  rcases hs.1.eq_or_lt with h|h
  · subst s
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      mem_nhdsWithin_of_mem_nhds ((hl M).eventually_lt_const he)] with t ht ht' hε
    rw [hy.initial,sub_zero]
    rcases ht.1.eq_or_lt with h|h
    · subst t
      rw [hy.initial]
      filter_upwards [Lp.coeFn_zero ℝ 2 (dx g)] with ξ h₀
      rw [h₀,Pi.zero_apply,abs_zero];exact he.le
    have hb := (hy.restrict ht.1 ht.2).lag_bound hg h (le_of_lt ht') (M := M)
      (ae_mono (dt_mono le_rfl ht.2) hm) hM
    rw [norm_zero,zero_div,zero_add] at hb
    exact hb.mono hε.le
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧ δ < s ∧
      nashFactor g * fourth δ * (10*(2*M)) < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h),
      ((hl (2*M)).mono_left nhdsWithin_le_nhds).eventually_lt_const he]
      with δ hδ hd hds hε using ⟨hδ,hd,hds,hε⟩
  obtain ⟨δ,hδ,hd,hds,hε⟩ := hsmall.exists
  have hy' : Tendsto (fun r => y (r-δ)) (𝓝[Icc 0 T] s) (𝓝 (y (s-δ))) := by
    refine Tendsto.comp (f := fun t => t-δ) (hy.continuous (s-δ) ⟨sub_nonneg.mpr hds.le,(sub_le_self s hδ.le).trans hs.2⟩)
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const δ) ?_)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hds)] with r hr hr'
    exact ⟨sub_nonneg.mpr (mem_Ioi.mp hr').le,(sub_le_self r hδ.le).trans hr.2⟩
  have hb := (((hy'.sub_const (y (s-δ))).norm.div_const δ).add_const (10*(2*M))).const_mul
    (nashFactor g * fourth δ)
  rw [sub_self,norm_zero,zero_div,zero_add] at hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hds),hb.eventually_lt_const hε]
    with t ht ht' hε'
  exact (hy.difference_at hg hm hM hδ hd.le ⟨hds.le,hs.2⟩ ⟨(mem_Ioi.mp ht').le,ht.2⟩).mono hε'.le

end HeatSelection
