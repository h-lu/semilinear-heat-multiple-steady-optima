module

public import HeatProof.WaveEscape

/-!
# Vanishing boundary slopes at high frequency
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Cubic

variable {R r s t a b c k l d M K L B C δ ε η θ ν : ℝ}
    {u v w h f j p q z y : ℝ → ℝ}
variable {n m : ℕ} {ψ φ : ℝ → ℝ}
variable {β : ℝ} {κ : Kernels} {X Y : H (segment r R)}
variable {A B Z H₁ H₂ J : H (segment r R)} {F G I : U (segment r R)}
    {P : Problem (segment r R)} {hp : Model P}
    {D : Linearized (κ.problem R r β θ M η) A B}
variable {x Q : ℝ → ℝ}
variable {ρ e σ' τ : ℕ → ℝ} {σ ι : ℕ → ℕ} {U₁ U₂ V₁ V₂ : ℕ → ℝ → ℝ}
variable {i : Side} {d₁ d₂ : Side → ℝ → ℝ} {g₁ g₂ : ℕ → ℝ → ℝ}
variable {G₁ G₂ : ∀ n, U (segment (ρ n) R)} {QQ : ℕ → ℝ → ℝ}

theorem Oscillation.trace_bound (ho : Oscillation (2*d) ν Q x y v w) (hd : 0 < d) :
    v 0^2+w 0^2 ≤ (x (2*d)^2+y (2*d)^2)/d/d := by
  have he := ho.system (by positivity)
  have h := (he.step le_rfl hd (by linarith)).2.1
  have h' := (he.step hd.le hd (by linarith)).1
  rw [zero_add] at h
  rw [← two_mul] at h'
  simpa only [sq] using h.trans (div_le_div_of_nonneg_right h' hd.le)

theorem zero_pair_limit {a b c : ℕ → ℝ} (h : Tendsto c atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, a n^2+b n^2 ≤ c n) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have h' : Tendsto (fun n => √(c n)) atTop (𝓝 0) := by simpa using h.sqrt
  constructor
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (he.mono fun n hn => Real.le_sqrt_of_sq_le (by
        rw [Function.comp_apply,sq_abs];exact (le_add_of_nonneg_right (sq_nonneg _)).trans hn)) h'
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (he.mono fun n hn => Real.le_sqrt_of_sq_le (by
      rw [Function.comp_apply,sq_abs];exact (le_add_of_nonneg_left (sq_nonneg _)).trans hn)) h'

theorem Wave.escape_slopes (hr : Tendsto ρ atTop (𝓝 0))
    (he : ∀ n, Wave (G₁ n) (G₂ n) (τ n) (QQ n) (U₁ n) (U₂ n) (V₁ n) (V₂ n))
    (hx : FieldLimit (-R) R U₁ x) (hy : FieldLimit (-R) R U₂ y)
    (hz : ∀ t ∈ Icc (-R) R, x t = 0 ∧ y t = 0) :
    TraceLimit R V₁ 0 ∧ TraceLimit R V₂ 0 := by
  have hR := (he 0).real.positive
  let d := R/4
  have hd : 0 < d := by unfold d;positivity
  have h : 2*d ∈ Icc 0 R := ⟨by positivity,by unfold d;linarith⟩
  have hh (i : Side) :
      Tendsto (fun n => inward i R (V₁ n) 0) atTop (𝓝 0) ∧
      Tendsto (fun n => inward i R (V₂ n) 0) atTop (𝓝 0) := by
    have h₁ := hz _ (i.mem h)
    have hl := (((((hx.face_limit i).atPoint _ h).pow 2).add
      (((hy.face_limit i).atPoint _ h).pow 2)).div_const d).div_const d
    simp only [face,h₁.1,h₁.2,zero_pow (by decide : 2 ≠ 0),add_zero,zero_div] at hl
    apply zero_pair_limit hl
    filter_upwards [hr.eventually (gt_mem_nhds (show 0 < R-2*d by unfold d;linarith))]
      with n hn
    exact ((he n).osc i (by linarith : 2*d ≤ R-ρ n)).trace_bound hd
  exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩

end HeatSelection.Cubic
