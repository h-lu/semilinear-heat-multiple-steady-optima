module

public import HeatProof.ValueCut

/-!
# Uniform convergence on the Hilbert ball from the fixed time-shift estimate
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}

variable {P : Problem g} {a b s t T : ℝ} {x c : H g} {y z : Path g} {u v : Input g}
variable {S R D E M L : ℝ}

/-- Only fixed positive shifts at a single initial datum are needed here. -/
def ShiftLimit (P : Problem g) : Prop :=
  ∀ (x : H g) (s : ℝ), 1 ≤ s →
    Tendsto (fun T => reduced P (s+T) x - reduced P T x) atTop (𝓝 0)

theorem ShiftLimit.uniformCauchy (h : ShiftLimit P) (hp : Model P) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, ∀ a ≥ N, ∀ b ≥ N, ∀ x : H g, ‖x‖ ≤ R →
      dist (reduced P a x) (reduced P b x) ≤ ε := by
  obtain ⟨K,hK,hc⟩ := hp.cut_comparison R
  obtain ⟨σ,hσ,hh⟩ := hp.reduced_subseq hK
  obtain ⟨N,hN⟩ := hh (ε/2) (half_pos hε)
  refine ⟨1+σ N,fun a ha b hb x hx => ?_⟩
  have h₁ : 1 ≤ a - σ N := le_sub_iff_add_le.mpr ha
  have h₂ : 1 ≤ b - σ N := le_sub_iff_add_le.mpr hb
  have ht : Tendsto (fun n => (σ n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
  have h₃ := ((h x _ h₁).sub (h x _ h₂)).comp ht
  rw [sub_self] at h₃
  have h₄ : Tendsto (fun k => dist (reduced P (a - σ N + σ k) x)
      (reduced P (b - σ N + σ k) x)) atTop (𝓝 0) := by
    have h₅ := h₃.abs
    rw [abs_zero] at h₅
    apply h₅.congr
    intro k
    simp only [Function.comp_apply,sub_sub_sub_cancel_right,Real.dist_eq]
  have h₅ := h₄.const_add ε
  rw [add_zero] at h₅
  apply ge_of_tendsto h₅
  filter_upwards [eventually_ge_atTop N] with k hk
  have hi := hc h₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx (hN k hk)
  have hj := hc h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hx (hN k hk)
  rw [sub_add_cancel,Real.dist_eq,abs_le] at hi hj
  simp only [Real.dist_eq]
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,
    le_abs_self (reduced P (a - σ N + σ k) x - reduced P (b - σ N + σ k) x),
    neg_le_abs (reduced P (a - σ N + σ k) x - reduced P (b - σ N + σ k) x)]

theorem ShiftLimit.limit (h : ShiftLimit P) (hp : Model P) : ∃ W, ValueLimit P W := by
  have hh (x : H g) : ∃ l, Tendsto (fun n : ℕ => reduced P n x) atTop (𝓝 l) := by
    apply cauchy_map_iff_exists_tendsto.mp
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h.uniformCauchy hp ‖x‖ (half_pos hε)
    obtain ⟨m,hm⟩ := exists_nat_gt N
    exact ⟨m,fun i hi j hj => (hN _ (hm.le.trans (by exact_mod_cast hi)) _
      (hm.le.trans (by exact_mod_cast hj)) x le_rfl).trans_lt (half_lt_self hε)⟩
  choose W hW using hh
  refine ⟨W,fun R _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := h.uniformCauchy hp R (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with T ht x hx
  refine lt_of_le_of_lt (le_of_tendsto ((hW x).dist (tendsto_const_nhds (x := reduced P T x)))
    ?_) (half_lt_self hε)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn
  exact hN _ hn T ht x (mem_closedBall_zero_iff.mp hx)

end HeatSelection
