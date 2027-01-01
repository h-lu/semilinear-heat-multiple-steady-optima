module

public import HeatProof.WallOrder

/-!
# A common linear rate of vanishing at the boundary
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


theorem wall_floor (hg : Allowed g) {x f : H g} (hd : Dirichlet x (x-f))
    (hf : Positive f) (hn : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ξ ∂dx g, c * wall g ξ ≤ x ξ := by
  obtain ⟨X,hX⟩ := graph_values hg hd
  have h : ∀ᵐ ξ ∂dx g, (x-f) ξ ≤ 1 * x ξ := by
    filter_upwards [hf,Lp.coeFn_sub x f] with ξ hp he
    rw [he,Pi.sub_apply,one_mul]
    exact sub_le_self _ hp
  have hz : (0:Space g) ∈ domain g := Metric.mem_ball_self hg.outer_pos
  have hp := strong_pos hg hd one_pos h hn hX 0 hz
  have hc := (hX.cont.mono subset_closure).continuousAt ((domain_open g).mem_nhds hz)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    (hc.tendsto.eventually (lt_mem_nhds (half_lt_self hp)))
  obtain ⟨α,hα,ha⟩ := lower_wall hg one_pos hz hδ
  let c := X 0/2/g.R^2
  have hr := hg.outer_pos
  have hc' : 0 < c := by unfold c;positivity
  let Y := wall g * gauss α 0
  have hY : ContDiff ℝ ∞ Y := (wall_smooth g).mul (gauss_smooth _ _)
  have hw : Dirichlet (field Y hY.continuous)
      (field (lap Y) (lap_smooth hY).continuous) := wall_dirichlet hg (gauss_smooth _ _)
  have hval := (values_smooth hg (gauss_smooth α 0)).smul c
  have ht := elliptic_le hg (hw.smul c) hd one_pos (by
    filter_upwards [hval.ae,hX.ae,dx_ae g,h,Lp.coeFn_smul c (field (lap Y)
      (lap_smooth hY).continuous),field_ae (hf := (lap_smooth hY).continuous)]
      with ξ hh hx hm hl hs hk
    rw [← hh,Pi.smul_apply,smul_eq_mul,hs,Pi.smul_apply,smul_eq_mul,hk]
    intro hlt
    rcases lt_or_ge (dist ξ 0) δ with hnear|hfar
    · have hle : Y ξ ≤ g.R^2 :=
        (mul_le_of_le_one_right ((wall_pos hg).mpr hm).le
          (show gauss α 0 ξ ≤ 1 from Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _)))).trans
            (sub_le_self _ (sq_nonneg _))
      have hh' := mul_le_mul_of_nonneg_left hle hc'.le
      rw [show c*g.R^2 = X 0/2 from div_mul_cancel₀ _ (by positivity)] at hh'
      exact ((hb hnear).not_ge ((hx.trans_lt hlt).le.trans hh')).elim
    have hh' : c * (1 * Y ξ) ≤ c * lap Y ξ :=
      mul_le_mul_of_nonneg_left (ha ξ hm hfar) hc'.le
    change 1 * (c * Y ξ - x ξ) ≤ _
    linarith only [hl,hh'])
  obtain ⟨b,hb,hb'⟩ := (isCompact_closedBall (0 : Space g) g.R).exists_forall_le'
    (gauss_smooth α (0 : Space g)).continuous.continuousOn (fun _ _ => Real.exp_pos _)
  refine ⟨c*b,mul_pos hc' hb,?_⟩
  filter_upwards [ht,hval.ae,dx_ae g] with ξ he hv hm
  rw [← hv,Pi.smul_apply,smul_eq_mul,Pi.mul_apply] at he
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (hb' ξ (Metric.ball_subset_closedBall hm))
    (mul_pos hc' ((wall_pos hg).mpr hm)).le).trans (by rwa [mul_assoc])

end HeatSelection.Switch
