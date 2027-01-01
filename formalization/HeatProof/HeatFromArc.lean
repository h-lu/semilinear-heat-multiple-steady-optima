module

public import HeatProof.IntegralHeat

/-!
# Recovery of the actual heat response from all its integrated increments
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace Spectral

variable {V A : Mat g} {S I : Set ℝ} {X Y Z f k : ℝ → E g} {a b s t r : ℝ}

variable {x : H g} {y z w v l : Path g}


theorem IntegralHeat.unique (hg : Allowed g) (hy : IntegralHeat (Icc s t) y w)
    (hz : IntegralHeat (Icc s t) z w) (hi : y s = z s) : EqOn y z (Icc s t) := by
  let d := y-z
  let D := fun t => ∫ r, d r ∂dt s t
  have hc : Integrable d (dt s t) := (hy.1.sub hz.1).integrableOn_Icc
  have hp : Primitive s t D d := ⟨hc,fun x _ => by simp [D,dt_same]⟩
  have he (r : ℝ) (hr : r ∈ Icc s t) : Dirichlet (D r) (d r) := by
    have hs : Icc s r ⊆ Icc s t := Icc_subset_Icc le_rfl hr.2
    have h := (hy.2.2 hs hr.1).sub (hz.2.2 hs hr.1)
    rw [sub_sub_sub_cancel_right,hi,sub_sub_sub_cancel_right,← intervalIntegral.integral_sub
      (on_integrable hy.1 hs hr.1) (on_integrable hz.1 hs hr.1)] at h
    unfold D
    rw [dt_integral hr.1]
    exact h
  intro r hr
  have hm := (hp.restrict le_rfl hr.2).weighted_bound (k := 0) hr.1
    (integrable_const (0:ℝ)) (by
      filter_upwards [dt_ae_closed s r] with u hu
      have ha := (he u ⟨hu.1,hu.2.trans hr.2⟩).energy hg
      linarith only [ha,mul_nonneg (gap_pos hg).le (sq_nonneg ‖D u‖)])
  have hs : D s = 0 := by simp [D,dt_same]
  simp only [hs,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,Real.exp_zero,one_mul,
    sub_zero,integral_zero] at hm
  have hn := norm_eq_zero.mp (sq_eq_zero_iff.mp (hm.antisymm (sq_nonneg _)))
  have hh := he r hr
  rw [hn] at hh
  exact sub_eq_zero.mp (hh.unique (Dirichlet.zero _))

theorem IntegralHeat.solve (hg : Allowed g) (hy : IntegralHeat (Icc 0 t) y w)
    (ht : 0 ≤ t) : LinearHeat t (y 0) w y := by
  obtain ⟨z,hz,_⟩ := LinearHeat.mesh hg ht (y 0) (dt_memLp hy.2.1 2)
  have h := hy.unique hg (integrated hg hz hy.2.1) hz.initial.symm
  refine ⟨ht,hz.forcing,hy.1,rfl,?_⟩
  intro r hr hrt
  obtain ⟨v,l,hv,he⟩ := hz.strong r hr hrt
  refine ⟨v,l,⟨hv.1,hv.2.1,?_,?_⟩,he⟩
  · intro q hq
    rw [h (show q ∈ Icc 0 t from ⟨hr.le.trans hq.1,hq.2⟩),h ⟨hr.le,hrt.le⟩]
    exact hv.2.2.1 q hq
  filter_upwards [hv.2.2.2,dt_ae_closed r t] with q hq hq'
  rwa [h (show q ∈ Icc 0 t from ⟨hr.le.trans hq'.1,hq'.2⟩)]

end Spectral
end HeatSelection.Switch
