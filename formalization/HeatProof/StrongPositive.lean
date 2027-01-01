module

public import HeatProof.InteriorComparison

/-!
# Strict positivity for the L² Dirichlet graph
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}


variable {u h : H g} {U₀ : Space g → ℝ} {M : ℝ}

theorem elliptic_nonneg (hg : Allowed g) (hu : Dirichlet u h) (hM : 0 < M)
    (hsub : ∀ᵐ ξ ∂dx g, u ξ < 0 → h ξ ≤ M * u ξ) : Positive u := by
  have he := elliptic_le hg (Dirichlet.zero g) hu hM (by
    filter_upwards [hsub,Lp.coeFn_zero ℝ 2 (dx g)] with ξ hs hz
    rw [hz,Pi.zero_apply]
    intro hn
    linarith only [hs hn])
  filter_upwards [he,Lp.coeFn_zero ℝ 2 (dx g)] with ξ h₁ h₀ using h₀.ge.trans h₁

theorem Values.some_pos (hu : Values u U₀) (hp : Positive u) (hn : u ≠ 0) :
    ∃ z ∈ domain g, 0 < U₀ z := by
  by_contra! h
  apply hn
  apply Lp.ext
  filter_upwards [hu.ae,hp,dx_ae g,Lp.coeFn_zero ℝ 2 (dx g)] with ξ he hξ hm h₀
  rw [h₀,Pi.zero_apply,← he]
  exact (h ξ hm).antisymm (hξ.trans_eq he.symm)

theorem Values.smul (h : Values u U₀) (c : ℝ) : Values (c • u) (c • U₀) :=
  ⟨continuousOn_const.smul h.cont,(h.ae.const_smul c).trans (Lp.coeFn_smul c u).symm,
    fun ξ hx => by rw [Pi.smul_apply,h.wall ξ hx,smul_zero]⟩

theorem strong_pos (hg : Allowed g) (hu : Dirichlet u h) (hM : 0 < M)
    (hsub : ∀ᵐ ξ ∂dx g, h ξ ≤ M * u ξ) (hn : u ≠ 0) (hU : Values u U₀) :
    ∀ ξ ∈ domain g, 0 < U₀ ξ := by
  have hpos := elliptic_nonneg hg hu hM (hsub.mono fun _ he _ => he)
  obtain ⟨z,hz,hz'⟩ := hU.some_pos hpos hn
  have hc := (hU.cont.mono subset_closure).continuousAt ((domain_open g).mem_nhds hz)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hc.tendsto.eventually (lt_mem_nhds (half_lt_self hz')))
  obtain ⟨α,hα,ha⟩ := lower_wall hg hM hz hδ
  let c := U₀ z / 2 / g.R^2
  have hr := hg.outer_pos
  have hc' : 0 < c := by unfold c; positivity
  have hw := (values_smooth hg (gauss_smooth α z)).smul c
  have hD := (wall_dirichlet hg (gauss_smooth α z)).smul c
  have hle := elliptic_le hg hD hu hM (by
    filter_upwards [hw.ae,hU.ae,dx_ae g,hsub,Lp.coeFn_smul c
      (field (lap (wall g * gauss α z)) (lap_smooth (w := wall g * gauss α z)
        ((wall_smooth g).mul (gauss_smooth α z))).continuous),
      field_ae (hf := (lap_smooth (w := wall g * gauss α z)
        ((wall_smooth g).mul (gauss_smooth α z))).continuous)] with x hx hy hm hl hs hk
    rw [← hx,Pi.smul_apply,smul_eq_mul,hs,Pi.smul_apply,smul_eq_mul,hk]
    intro hlt
    have hdist : δ ≤ dist x z := by
      by_contra! hh
      have hb : (wall g * gauss α z) x ≤ g.R^2 := by
        rw [Pi.mul_apply]
        apply (mul_le_of_le_one_right ((wall_pos hg).mpr hm).le
          (show gauss α z x ≤ 1 from Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _)))).trans
        exact sub_le_self _ (sq_nonneg _)
      have hh' := mul_le_mul_of_nonneg_left hb hc'.le
      rw [show c*g.R^2 = U₀ z/2 from div_mul_cancel₀ _ (by positivity)] at hh'
      exact (hd hh).not_ge (hy.trans_lt hlt |>.le.trans hh')
    linarith only [mul_le_mul_of_nonneg_left (ha x hm hdist) hc'.le,hl])
  intro ξ hξ
  exact lt_of_lt_of_le (mul_pos hc' (mul_pos ((wall_pos hg).mpr hξ) (Real.exp_pos _))) (hw.le hU hle ξ hξ)

end HeatSelection.Switch
