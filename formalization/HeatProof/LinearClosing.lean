module

public import HeatProof.FastDecay

/-!
# Closing each diagonal heat equation with arbitrary distributed forcing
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


variable {R : ℝ}

theorem linear_closure (hg : Allowed g) (ht : 0 < t) (hw : MemLp w 2 (dt 0 t)) :
    ∃ y, LinearHeat t (y 0) w y ∧ y t = y 0 := by
  choose Y hY using fun x => (LinearHeat.mesh hg ht.le x hw).imp fun _ h => h.1
  let F := fun x => Y x t
  let k : NNReal := ⟨Real.exp (-(gap g*t)),(Real.exp_pos _).le⟩
  have hc : ContractingWith k F := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul fun x a => ?_⟩
    · change Real.exp (-(gap g*t)) < 1
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (gap_pos hg) ht))
    have hz := (hY x).sub (hY a)
    rw [sub_self] at hz
    have hh := (hz.free hg).contract (HeatSelection.Steady.zero (pure_model hg) |>.heat hg ht.le)
      (pure_model hg) (right_mem_Icc.mpr ht.le) EventuallyEq.rfl
    simpa only [F,k,dist_zero_right,Pi.sub_apply,dist_eq_norm,sub_zero] using! hh
  let x := hc.fixedPoint F
  exact ⟨Y x,by rw [(hY x).initial]; exact hY x,hc.fixedPoint_isFixedPt.trans (hY x).initial.symm⟩

theorem linear_bound (hg : Allowed g) (ht : 0 < t)
    (hy : LinearHeat t (y 0) w y) (he : y t = y 0)
    (hr : 0 ≤ R) (hw : ∀ u ∈ Icc 0 t, ‖w u‖ ≤ R) :
    StateBound y t (R/gap g) := by
  refine stable_loop ht hr hg he ?_
  intro u hu
  refine weighted_trace_bound (hy.continuous.mono (Icc_subset_Icc_right hu.2))
    hu.1 (integrable_const _) ?_
  intro a ha h'
  obtain ⟨v,l,hv,hh⟩ := hy.interior ha h' hu.2
  refine ⟨_,hv.primitive,?_⟩
  filter_upwards [hh,hv.2.2.2,dt_ae_closed a u] with r h₁ h₂ h₃
  apply young_sq _ _ _ _ (gap_pos hg)
  have hi := (real_inner_le_norm (y r) (w r)).trans (mul_le_mul_of_nonneg_left
    (hw r ⟨ha.le.trans h₃.1,h₃.2.trans hu.2⟩) (norm_nonneg _))
  rw [h₁,inner_add_right]
  linarith only [hi,h₂.energy hg]

end Spectral
end HeatSelection.Switch
