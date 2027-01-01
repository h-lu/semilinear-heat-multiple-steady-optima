module

public import HeatProof.LoopGraph

/-!
# Spatial Lipschitz estimates for genuine periodic responses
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

theorem join_input_diff_le (ht : 0 ≤ T) (hm : ∀ᵐ r ∂dt 0 T, ‖U r-V r‖ ≤ M) :
    ∀ᵐ r ∂dt 0 (T+T), ‖joinAt T U U r - joinAt T V V r‖ ≤ M := by
  have he := join_input_le (u := U-V) (v := U-V) ht ht hm hm
  filter_upwards [he] with r hr
  unfold joinAt at *
  by_cases h : r ≤ T <;> simpa only [h,ite_true,ite_false,Pi.sub_apply] using hr

theorem Model.loop_sup (hp : Model P) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃T δ : ℝ⦄ ⦃U V : Input g⦄ ⦃y z : Path g⦄,
    1 ≤ T → Loop P T U y → Loop P T V z →
    (∀ᵐ r ∂dt 0 T, ‖U r‖ ≤ M) → (∀ᵐ r ∂dt 0 T, ‖V r‖ ≤ M) →
    0 ≤ δ → (∀ᵐ r ∂dt 0 T, ‖U r-V r‖ ≤ δ) →
      ∀ t ∈ Icc 0 T, BoundedBy (y t-z t) (K*δ) := by
  let S := smoothSize g (M/gap g) M
  obtain ⟨C,hC⟩ := hp.reaction_lipschitz S
  have hg := gap_pos hp.geometry
  let B := 1 + |C| / gap g
  have hB : 0 ≤ B := by unfold B; positivity
  have hn := nashFactor_pos g
  refine ⟨smoothSize g (1/gap g) B,by unfold smoothSize; positivity,?_⟩
  intro T δ U V y z ht hy hz hu hv hδ hd t h₀
  have hy' := hy.double hp
  have hz' := hz.double hp
  have ht' := ht.trans (le_add_of_nonneg_right hy.1.le)
  have hm := join_input_diff_le hy.1.le hd
  have hh := hy'.difference_bound hz' hp hm hδ
  obtain ⟨v,h,F,hv',_,he⟩ := hy'.balance hp
  obtain ⟨q,l,G,hq,_,he'⟩ := hz'.balance hp
  have hi : ∀ᵐ r ∂dt 0 (T+T), ‖(v-q) r - (h-l) r‖ ≤ B*δ := by
    filter_upwards [he,he',hm,dt_ae_closed 0 (T+T)] with r hr hr' hd' hx
    have hf := hC
      (hy'.bound hp ht' (join_input_le hy.1.le hy.1.le hu hu) hM hx)
      (hz'.bound hp ht' (join_input_le hz.1.le hz.1.le hv hv) hM hx) hr.1 hr'.1
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,eq_sub_of_add_eq hr.2,eq_sub_of_add_eq hr'.2,
      sub_sub_sub_comm,force,force,← map_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometry.norm_map]
    refine (add_le_add hd' (hf.trans (mul_le_mul (le_abs_self C) (hh r hx)
      (norm_nonneg _) (abs_nonneg _)))).trans_eq ?_
    unfold B
    ring
  let r := T+t
  have h₁ : 1 ≤ r := ht.trans (le_add_of_nonneg_right h₀.1)
  have h₂ : r ≤ T+T := add_le_add_right h₀.2 _
  have h₃ := sub_nonneg.mpr h₁
  have hh' := ((hv'.sub hq).restrict h₃ h₂).unit hp.geometry (by ring)
    (hh (r-1) ⟨h₃,(sub_le_self _ zero_le_one).trans h₂⟩)
    (ae_mono (dt_mono h₃ h₂) hi) (mul_nonneg hB hδ)
  have h₄ : smoothSize g (δ/gap g) (B*δ) = smoothSize g (1/gap g) B * δ := by
    unfold smoothSize;ring
  rw [Pi.sub_apply,show joinAt T y y r = y t from join_right hy.2.2 hy.1.le h₀,
    show joinAt T z z r = z t from join_right hz.2.2 hz.1.le h₀,h₄] at hh'
  exact hh'

end HeatSelection
