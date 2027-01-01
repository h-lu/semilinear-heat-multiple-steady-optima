module

public import HeatProof.LoopQuadratic

/-!
# Both real phases of the complex harmonic problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b p q x y h l f j : H g} {u v : U g} {R A M K : ℝ}
variable {ν σ : ℝ} {i k z w : H g}
variable {D : Linearized P a p} {hg : Allowed g} {hp : Model P}
variable {T : ℝ}

def WavePeriod (ν T : ℝ) : Prop :=
  Function.Periodic (fun t => Real.cos (ν*t)) T ∧
    Function.Periodic (fun t => Real.sin (ν*t)) T

theorem WavePeriod.nat_mul (h : WavePeriod ν T) (n : ℕ) : WavePeriod ν (n*T) :=
  ⟨h.1.nat_mul n,h.2.nat_mul n⟩

theorem wave_period (ν A : ℝ) : ∃ T : ℝ, A < T ∧ WavePeriod ν T := by
  by_cases hν : ν = 0
  · exact ⟨A+1,lt_add_one _,fun _ => by simp [hν],fun _ => by simp [hν]⟩
  let t := ν⁻¹ * (2*Real.pi)
  have h₀ : WavePeriod ν t :=
    ⟨Real.cos_periodic.const_mul ν,Real.sin_periodic.const_mul ν⟩
  have ht : WavePeriod ν |t| := by
    rcases le_total 0 t with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact ⟨h₀.1.neg,h₀.2.neg⟩
  have hh : 0 < |t| := abs_pos.mpr (by unfold t;positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (A/|t|)
  exact ⟨n*|t|,(div_lt_iff₀ hh).mp hn,ht.nat_mul n⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wave (ν : ℝ) (a b : E) (t : ℝ) := Real.cos (ν*t) • a - Real.sin (ν*t) • b

@[simp] theorem wave_zero (ν : ℝ) (a b : E) : wave ν a b 0 = a := by simp [wave]

theorem WavePeriod.wave (h : WavePeriod ν T) (a b : E) :
    Function.Periodic (HeatSelection.wave ν a b) T :=
  fun t => congrArg₂ (fun c d : ℝ => c • a - d • b) (h.1 t) (h.2 t)

theorem wave_cont (ν : ℝ) (a b : E) : Continuous (wave ν a b) := by unfold wave;fun_prop

theorem wave_bound (ν : ℝ) (a b : E) (t : ℝ) : ‖wave ν a b t‖ ≤ ‖a‖+‖b‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

end

theorem Harmonic.wave_loop (h : Harmonic D ν (inject hg u) (inject hg v) x y)
    (ht : WavePeriod ν T) (hT : 0 ≤ T) :
    LinearLoop hg D T (wave ν u v) (wave ν x y) := by
  have hc (t : ℝ) : HasDerivAt (fun r => Real.cos (ν*r)) (-Real.sin (ν*t)*ν) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ν).cos
  have hs (t : ℝ) : HasDerivAt (fun r => Real.sin (ν*r)) (Real.cos (ν*t)*ν) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ν).sin
  have h₁ := (h.1.frozen 0 T).mul hT (by fun_prop) hc
  have h₂ := (h.2.frozen 0 T).mul hT (by fun_prop) hs
  refine ⟨by simpa only [zero_add] using ht.wave x y 0,_,_,h₁.sub h₂,?_⟩
  filter_upwards with t
  simp only [Pi.sub_apply,Pi.zero_apply,smul_zero,add_zero,wave,map_sub,map_smul,
    neg_mul,neg_smul,mul_smul,smul_sub,smul_add]
  abel

end HeatSelection
