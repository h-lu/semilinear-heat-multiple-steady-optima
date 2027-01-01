module

public import HeatProof.HeatSeparation

/-!
Position of the large terminal trace relative to the first heat mode
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

namespace PrincipalHeat
variable {hg : Allowed g} {x y z : H g} {r t s T k : ℝ} {u v f : Path g}

namespace Mode
variable (p : Mode g)


variable {D : Datum g}

def lag (w : D.Well) := Real.log (w.ε⁻¹)/p.rate

def height (D : Datum g) := D.threshold*⟪bump D.test,p.φ⟫_ℝ

def signal (D : Datum g) (s : ℝ) := Real.exp (p.rate*s) • p.height D • p.φ

theorem lag_nn (w : D.Well) : 0 ≤ p.lag w :=
  div_nonneg (Real.log_nonneg (one_le_inv₀ w.ep |>.mpr w.range.small)) p.pos.le

theorem lag_top {w : ℕ → D.Well} (h : Datum.Small w) :
    Tendsto (fun n => p.lag (w n)) atTop atTop := by
  have ht : Tendsto (fun n => (w n).ε) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun _ => (w _).ep⟩
  exact (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)).atTop_div_const p.pos

theorem lag_identity (w : D.Well) : Real.exp (p.rate*p.lag w) = w.ε⁻¹ := by
  rw [lag,mul_div_cancel₀ _ p.pos.ne',Real.exp_log (inv_pos.mpr w.ep)]

theorem adjust (w : D.Well) (s : ℝ) :
    Real.exp (-p.rate*s)*(w.l/w.ε) = Real.exp (p.rate*(p.lag w-s))*w.l := by
  rw [mul_sub,Real.exp_sub,p.lag_identity,neg_mul,Real.exp_neg,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem height_pos (D : Datum g) : 0 < p.height D := by
  have hx : Positive (bump D.test) := (bump_eq D.test).mono fun _ h => h.ge.trans' (D.pos _)
  have hn : bump D.test ≠ 0 := fun h => D.not_zero
    ((bump_eq D.test).symm.trans (h ▸ Lp.coeFn_zero ℝ 2 (dx g)))
  exact mul_pos D.threshold_pos (strict_inner hx hn (p.strict D.hg))

theorem dissipate (hg : Allowed g) (hu : Response T x 0 u) :
    ‖u T‖ ≤ Real.exp (-p.rate*T)*‖x‖ := by
  apply hu.decay
  intro s hs ht
  obtain ⟨v,l,hv,he⟩ := hu.trace s hs ht
  refine ⟨v,hv.primitive,?_⟩
  filter_upwards [he,hv.2.2.2] with t h₁ hd
  have hh := Picone.scalar hg p.ground.pos p.ground.floor p.ground.diagonal p.ground.graph hd
  rw [smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  rw [h₁,Pi.zero_apply,zero_sub,← sub_eq_add_neg,← neg_sub _ (l t),inner_neg_right,
    ← sub_eq_add_neg,sub_nonpos]
  exact hh

end Mode

end PrincipalHeat
end HeatSelection.Switch
