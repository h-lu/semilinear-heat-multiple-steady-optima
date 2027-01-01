module

public import HeatProof.WallConvergence

/-!
# The convergent wall series solves the nonlinear parabolic equation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {T D A E N : ℝ} {n m i k : ℕ} {U V : ℕ → ℝ → ℝ}

theorem HeatJets.pde (h : HeatJets ε U) (hd : Scale ε D) (hs : |s| ≤ D) (t : ℝ) :
    series (shiftCoeff (shiftCoeff U)) t s = series (timeCoeff U) t s + series U t s^3 := by
  have hk := (h.second_space hd).summable t hs
  have hl := (h.time hd).summable t hs
  rw [← sub_eq_iff_eq_add', (h.main hd).cube hs,series,series,series,← hk.tsum_sub hl]
  refine tsum_congr fun n => ?_
  have e : shiftCoeff (shiftCoeff U) n t = divisor n*U (n+2) t := by
    unfold shiftCoeff divisor
    rw [Nat.cast_add,Nat.cast_one,show n+1+1=n+2 by omega]
    ring
  rw [e,h.step,timeCoeff]
  ring

theorem HeatJets.time_deriv (h : HeatJets ε U) (hd : Scale ε D) (hs : |s| ≤ D) (t : ℝ) :
    HasDerivAt (fun x => series U x s) (series (timeCoeff U) t s) t :=
  (h.main hd).time (h.time hd) (fun n => (h.bound n).smooth.differentiable (by simp)) hs t

theorem HeatJets.space_deriv (h : HeatJets ε U) (hd : Scale ε D) (hs : |s| < D) (t : ℝ) :
    HasDerivAt (series U t) (series (shiftCoeff U) t s) s :=
  (h.main hd).space (h.first_space hd) hs t

theorem HeatJets.space_deriv₂ (h : HeatJets ε U) (hd : Scale ε D) (hs : |s| < D) (t : ℝ) :
    HasDerivAt (series (shiftCoeff U) t) (series (shiftCoeff (shiftCoeff U)) t s) s :=
  (h.first_space hd).space (h.second_space hd) hs t

theorem HeatJets.wall (h : HeatJets ε U) (hd : Scale ε D) (t : ℝ) :
    series U t 0 = 0 := by
  rw [(h.main hd).at_zero (zero_le_one.trans hd.outer),h.zero]

theorem HeatJets.periodic (h : HeatJets ε U) : Function.Periodic (series U) (cycle ε) := by
  intro t
  ext s
  unfold series
  exact tsum_congr fun n => by rw [(h.bound n).periodic t]

theorem scale_exists (R : ℝ) (hR : 0 < R) : ∃ ε, Scale ε (2*R+1) := by
  let D := 2*R+1
  have hD : 0 < D := by unfold D;positivity
  refine ⟨1/(8*D),by positivity,by linarith,?_⟩
  change 4*(1/(8*D))*D < 1
  field_simp
  norm_num

end HeatSelection.Cubic
