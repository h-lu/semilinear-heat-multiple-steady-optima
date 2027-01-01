module

public import HeatProof.FastTerminal

/-!
# The slow comparison pair is a lower solution for the secant on the interior interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral PrincipalHeat
namespace Datum.Well
variable {D : Datum g} {w : D.Well} {K T z M C s t r k e a b c d : ℝ}
    {X Y : ℝ → E g} {S : Set ℝ} {p : Mode g}


def Supports (w : D.Well) (m : D.SlowTest k) (a : ℝ) :=
  ∀ᵐ ξ ∂dx g, ∀ r : ℝ, |r| ≤ a → m.j ξ ≤ w.gain ξ r*m.x ξ

theorem supports_small (m : D.SlowTest k) :
    ∃ a : ℝ, 0 < a ∧ ForSmall (D := D) (fun w => w.Supports m a) := by
  obtain ⟨M,hM,hm⟩ := cap_of_bound (m.state.bounded D.hg)
  obtain ⟨N,hN,hn⟩ := D.weight_bound
  let F := fun p : ℝ × ℝ => p.1*bend p.2
  have hc : ContinuousAt F (D.threshold,0) := (show Continuous F from continuous_fst.mul
    (Local.bend_lip.continuous.comp continuous_snd)).continuousAt
  obtain ⟨a,ha,hu⟩ := Metric.continuousAt_iff.mp hc (m.gap/(N*M))
    (div_pos m.pos (mul_pos hN hM))
  refine ⟨_,half_pos ha,forSmall fun W h => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp h.small.level _ ha] with n he
  filter_upwards [hm,hn,m.load] with ξ hx hq hj r hr
  have hs : dist ((W n).l,r) (D.threshold,0) < a := by
    rw [Prod.dist_eq,Real.dist_eq r,sub_zero]
    exact max_lt he (hr.trans_lt (half_lt_self ha))
  have hi := hu hs
  simp only [Real.dist_eq,F,bend_zero,mul_one] at hi
  have hh := mul_le_mul_of_nonneg_left (show |D.N ξ*m.x ξ| ≤ N*M by
    rw [abs_mul];exact mul_le_mul hq hx (abs_nonneg _) hN.le)
    (abs_nonneg (D.threshold-(W n).l*bend r))
  rw [← abs_mul] at hh
  rw [abs_sub_comm] at hi
  have hv := (le_abs_self _).trans (hh.trans ((lt_div_iff₀ (mul_pos hN hM)).mp hi).le)
  unfold gain
  linarith only [hv,hj]

theorem Supports.on_pulse {m : D.SlowTest k} (h : w.Supports m a) (hd : 0 < d)
    (hx : BoundedBy (X t).1 a) (hy : BoundedBy (Y t).1 a) :
    ∀ᵐ ξ ∂dx g, ∀ r ∈ uIcc ((X t).1 ξ) ((Y t).1 ξ),
      run k d 0 m.j t ξ ≤ w.gain ξ r*run k d 0 m.x t ξ := by
  filter_upwards [h,hx,hy,Lp.coeFn_smul (pulse k d 0 t) m.j,
    Lp.coeFn_smul (pulse k d 0 t) m.x] with ξ hu he hf hj hx r hr
  have ha := abs_le.mpr (uIcc_subset_Icc (abs_le.mp he) (abs_le.mp hf) hr)
  rw [run,hj,Pi.smul_apply,smul_eq_mul,run,hx,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu r ha) (pulse_pos _ _ _ hd).le

end Datum.Well
end HeatSelection.Switch
