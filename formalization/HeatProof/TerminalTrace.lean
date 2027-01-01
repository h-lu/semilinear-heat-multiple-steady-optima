module

public import HeatProof.ExitClock

/-!
The homogeneous part of the terminal adjoint on the translated window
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


variable {D : Datum g} {w : D.Well}

theorem trace_bound (hu : Response T (basePrice D.test w.ε w.l) 0 u) :
    ‖u T‖ ≤ Real.exp (p.rate*(p.lag w-T))*(D.threshold*‖bump D.test‖) := by
  have hh := p.dissipate D.hg hu
  rw [basePrice,norm_smul_of_nonneg (div_nonneg w.l_pos.le w.ep.le),
    ← mul_assoc,p.adjust,mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w.l_lt.le
    (norm_nonneg _)) (Real.exp_pos _).le)

def deviation (D : Datum g) := bump D.test - ⟪bump D.test,p.φ⟫_ℝ • p.φ

theorem trace_error (D : Datum g) :
    ∃ k : ℝ, 0 < k ∧ ∀ {w : D.Well} {T : ℝ} {u : Path g},
    Response T (basePrice D.test w.ε w.l) 0 u →
    ‖u T - Real.exp (p.rate*(p.lag w-T)) • (w.l*⟪bump D.test,p.φ⟫_ℝ) • p.φ‖ ≤
      Real.exp (-k*T)*Real.exp (p.rate*(p.lag w-T))*w.l*‖p.deviation D‖ := by
  obtain ⟨k,hk,hh⟩ := p.separate D.hg
  refine ⟨k,hk,?_⟩
  intro w T u hu
  have he := hh hu
  rw [basePrice,real_inner_smul_left,← smul_smul (w.l/w.ε),← smul_sub,
    norm_smul_of_nonneg (div_nonneg w.l_pos.le w.ep.le),smul_smul (Real.exp _) (w.l/w.ε),
    p.adjust,← smul_smul,smul_smul w.l] at he
  apply he.trans
  rw [show -(p.rate+k)*T = -k*T+ -p.rate*T by ring,Real.exp_add,
    ← mul_assoc, mul_assoc _ _ (w.l/w.ε),p.adjust,← mul_assoc]
  exact le_rfl

theorem trace_limit {W : ℕ → D.Well} {T : ℕ → ℝ} {U : ℕ → Path g} {r : ℝ}
    (hw : Datum.Small W) (ht : Tendsto (fun n => p.lag (W n)-T n) atTop (𝓝 r))
    (hu : ∀ᶠ n in atTop, Response (T n) (basePrice D.test (W n).ε (W n).l) 0 (U n)) :
    Tendsto (fun n => U n (T n)) atTop (𝓝 (p.signal D r)) := by
  have hT : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [(p.lag_top hw).eventually (eventually_ge_atTop (c+(r+1))),
      ht.eventually_le_const (lt_add_one r)] with n h₁ h₂
    linarith only [h₁,h₂]
  obtain ⟨k,hk,hh⟩ := p.trace_error D
  have he := (ht.const_mul p.rate).rexp
  have hz := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop hk)
  have hd := (((hz.mul he).mul hw.level).mul_const ‖p.deviation D‖)
  simp only [zero_mul,Function.comp_def,← neg_mul] at hd
  have hb := he.smul ((hw.level.mul_const ⟪bump D.test,p.φ⟫_ℝ).smul (tendsto_const_nhds (x := p.φ)))
  have he' : Tendsto (fun n => U n (T n) -
      Real.exp (p.rate*(p.lag (W n)-T n)) • ((W n).l*⟪bump D.test,p.φ⟫_ℝ) • p.φ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (hu.mono fun _ hn => hh hn) hd)
  simpa only [sub_add_cancel,zero_add,signal,height] using he'.add hb

end Mode

end PrincipalHeat
end HeatSelection.Switch
