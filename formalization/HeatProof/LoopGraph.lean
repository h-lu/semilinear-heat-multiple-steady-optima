module

public import HeatProof.FrequencyFailure

/-!
# Periodic traces and stability with a bounded forcing difference
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b x : H g} {s t T R M C B J K L ε δ ν : ℝ}
    {u v : U g} {U V : Input g} {y z w p q h l F : Path g}
    {D : Linearized P a b} {hp : Model P}

theorem Loop.double (hy : Loop P T U y) (hp : Model P) :
    Loop P (T+T) (joinAt T U U) (joinAt T y y) := by
  have h₁ : Heat P T (y T) U y := hy.2.2.symm ▸ hy.2.1
  refine ⟨add_pos hy.1 hy.1,?_,?_⟩
  · rw [join_left (left_mem_Icc.mpr hy.1.le)]
    exact hy.2.1.join h₁ hp
  rw [hy.2.1.join_end h₁,join_left (left_mem_Icc.mpr hy.1.le),hy.2.2]

theorem Loop.balance (hy : Loop P T U y) (hp : Model P) :
    Balance P 0 T y (force hp.geometry U) := by
  have h := (hy.double hp).2.1.balance hp.geometry (s := T+0) (by simpa using hy.1)
    (show T+0 < T+T from add_lt_add_right hy.1 _) le_rfl
  exact (Balance.translate (a := T) h).congr (join_right hy.2.2 hy.1.le)
    ((join_right_ae (a := T) (b := T) (v := U) (w := U)).fun_comp (inject hp.geometry)) hy.1.le

theorem stable_loop (hT : 0 < T) (hM : 0 ≤ M) (hg : Allowed g) (he : y T = y 0)
    (h : ∀ t ∈ Icc 0 T,
      Real.exp (gap g*t)*‖y t‖^2-‖y 0‖^2 ≤
        ∫ r, Real.exp (gap g*r)*(M^2/gap g) ∂dt 0 t) :
    StateBound y T (M/gap g) := by
  have hk := gap_pos hg
  have h₁ := h _ (right_mem_Icc.mpr hT.le)
  rw [he,growth_integral hk hT.le] at h₁
  have h₂ : ‖y 0‖^2 ≤ M^2/gap g^2 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk hT)))
    linarith only [h₁]
  intro t ht
  have ht' := h t ht
  rw [growth_integral hk ht.1] at ht'
  apply le_of_sq_le_sq _ (div_nonneg hM hk.le)
  rw [div_pow]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (gap g*t))
  linarith only [h₂,ht']

theorem Loop.difference_bound (hy : Loop P T U y) (hz : Loop P T V z) (hp : Model P)
    (hm : ∀ᵐ r ∂dt 0 T, ‖U r-V r‖ ≤ M) (hM : 0 ≤ M) : StateBound (y-z) T (M/gap g) := by
  have hg := gap_pos hp.geometry
  refine stable_loop hy.1 hM hp.geometry (by simp only [Pi.sub_apply,hy.2.2,hz.2.2]) ?_
  intro t ht
  have hi := norm_sq_integrable (hy.2.1.2.1.sub hz.2.1.2.1)
  refine (hy.2.1.stability hz.2.1 hp ht).trans
    (integral_mono_ae (weighted_integrable _ ((hi.mono_measure (dt_mono le_rfl ht.2)).div_const _))
      (weighted_integrable _ (integrable_const _)) ?_)
  filter_upwards [ae_mono (dt_mono le_rfl ht.2) hm] with r hr
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) hg.le) (Real.exp_pos _).le

theorem Loop.norm_bound (hy : Loop P T U y) (hp : Model P)
    (hm : ∀ᵐ r ∂dt 0 T, ‖U r‖ ≤ M) (hM : 0 ≤ M) : StateBound y T (M/gap g) := by
  have h := hy.difference_bound ((Steady.zero hp).loop hp.geometry hy.1) hp
    (M := M) (by simpa using hm) hM
  simpa only [show (fun _ : ℝ => (0 : H g)) = 0 from rfl,sub_zero] using h

theorem Loop.bound (hy : Loop P T U y) (hp : Model P) (ht : 1 ≤ T)
    (hm : ∀ᵐ r ∂dt 0 T, ‖U r‖ ≤ M) (hM : 0 ≤ M) (hr : t ∈ Icc 0 T) :
    BoundedBy (y t) (smoothSize g (M/gap g) M) := by
  have hu := join_input_le hy.1.le hy.1.le hm hm
  have hd := hy.double hp
  have he := hd.2.1.after_one hp (hd.norm_bound hp hu hM) hu hM
    (show T+t ∈ Icc 1 (T+T) from ⟨ht.trans (le_add_of_nonneg_right hr.1),add_le_add_right hr.2 _⟩)
  exact (join_right hy.2.2 hy.1.le hr : joinAt T y y (T+t) = y t) ▸ he

end HeatSelection
