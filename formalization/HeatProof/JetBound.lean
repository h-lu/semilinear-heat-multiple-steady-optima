module

public import HeatProof.CubicWells
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth periodic functions with exponential bounds on time derivatives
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

structure JetBound (T A L : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : Function.Periodic f T
  bound : ∀ n t, |iteratedDeriv n f t| ≤ A*L^n

theorem JetBound.smooth_n (h : JetBound T A L f) (n : ℕ) :
    ContDiff ℝ n f := h.smooth.of_le (by simp)

theorem JetBound.mono (h : JetBound T A L f) (ha : A ≤ B)
    (hl : L ≤ K) (ha' : 0 ≤ A) (hl' : 0 ≤ L) : JetBound T B K f :=
  ⟨h.smooth,h.periodic,fun n t => (h.bound n t).trans (by have := ha'.trans ha;gcongr)⟩

theorem JetBound.zero (T A L : ℝ) (ha : 0 ≤ A) (hl : 0 ≤ L) :
    JetBound T A L (fun _ => 0) := by
  refine ⟨contDiff_const,fun _ => rfl,fun n t => ?_⟩
  cases n with
  | zero => simpa using ha
  | succ n =>
    rw [iteratedDeriv_const]
    simpa using (show 0 ≤ A*L^(n+1) by positivity)

theorem JetBound.add (hf : JetBound T A L f) (hg : JetBound T B L h) :
    JetBound T (A+B) L (fun t => f t+h t) := by
  refine ⟨hf.smooth.add hg.smooth,fun t => by rw [hf.periodic t,hg.periodic t],fun n t => ?_⟩
  rw [iteratedDeriv_fun_add ((hf.smooth_n n).contDiffAt)
    ((hg.smooth_n n).contDiffAt),add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound n t) (hg.bound n t))

theorem JetBound.scale (hf : JetBound T A L f) (hc : 0 ≤ c) :
    JetBound T (c*A) L (fun t => c*f t) := by
  refine ⟨contDiff_const.mul hf.smooth,fun t => by rw [hf.periodic t],fun n t => ?_⟩
  rw [iteratedDeriv_const_mul_field,abs_mul,abs_of_nonneg hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound _ _) hc

theorem JetBound.diff (hf : JetBound T A L f) : JetBound T (A*L) L (deriv f) := by
  refine ⟨hf.smooth.deriv' (n := ∞),?_,fun n t => ?_⟩
  · intro t
    rw [← deriv_comp_add_const f T t,show (fun x => f (x+T)) = f from funext hf.periodic]
  rw [← iteratedDeriv_succ',mul_assoc,← pow_succ']
  exact hf.bound _ _

end HeatSelection.Cubic
