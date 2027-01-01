module

public import HeatProof.ValueLimit

/-!
# Bounded corrections with asymptotically nonpositive second differences
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection
variable {g : Geometry}


section RealTime

variable {f : ℝ → ℝ} {s A C δ : ℝ}

private theorem increments (hs : 0 ≤ s) (hδ : 0 < δ)
    (h : ∀ t ≥ A, f (s+(s+t)) - f (s+t) ≤ f (s+t) - f t + δ)
    {t : ℝ} (ht : A ≤ t) (n : ℕ) :
    f (s+(n*s+t)) - f (n*s+t) ≤ f (s+t) - f t + n*δ ∧
    f (n*s+t) - f t ≤ n*(f (s+t) - f t) + n^2*δ ∧
    n*(f (s+(n*s+t)) - f (n*s+t)) - n^2*δ ≤ f (n*s+t) - f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk := h (n*s+t) (ht.trans (le_add_of_nonneg_left (by positivity)))
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*s),add_assoc s]
    have h₀ : 0 ≤ (n:ℝ)*δ := by positivity
    exact ⟨by linarith only [ih.1,hk],by linarith only [ih.1,ih.2.1,h₀,hδ],
      by linarith only [ih.2.2,hk,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n),h₀]⟩

theorem shift_of_second_difference (hs : 0 ≤ s) (hC : 0 ≤ C) (hb : ∀ t ≥ 0, |f t| ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, f (s+T) + f (T-s) - 2*f T ≤ ε) :
    Tendsto (fun t => f (s+t)-f t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (4*C/ε)
  have hn₀ : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn' := (div_lt_iff₀ hε).mp hn
  let δ := ε/(2*n)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (n:ℝ)^2*δ = n*ε/2 := by unfold δ;field_simp
  obtain ⟨A,hA⟩ := eventually_atTop.mp (he _ hδ)
  have h (t : ℝ) (ht : max A 0 ≤ t) :
      f (s+(s+t)) - f (s+t) ≤ f (s+t) - f t + δ := by
    have h₁ := hA (s+t) ((le_max_left _ _).trans (ht.trans (le_add_of_nonneg_left hs)))
    rw [add_sub_cancel_left] at h₁
    linarith only [h₁]
  filter_upwards [eventually_ge_atTop (max A 0 + n*s)] with t ht
  have h₀ : 0 ≤ (n:ℝ)*s := by positivity
  have h₁ : max A 0 ≤ t := (le_add_of_nonneg_right h₀).trans ht
  have h₂ := le_sub_iff_add_le.mpr ht
  have h₃ := (increments hs hδ h h₁ n).2.1
  have h₄ := (increments hs hδ h h₂ n).2.2
  rw [add_sub_cancel] at h₄
  have ht₀ := (le_max_right _ _).trans h₁
  have hl := abs_le.mp (hb t ht₀)
  have hu := abs_le.mp (hb _ (add_nonneg h₀ ht₀))
  have hv := abs_le.mp (hb _ ((le_max_right _ _).trans h₂))
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hn₀.le <;>
    linarith only [h₃,h₄,hδ',hn',hl.1,hl.2,hu.1,hv.1]

end RealTime

theorem Model.shift_of_stretch {P : Problem g} (hp : Model P)
    (he : ∀ (x : H g) (s : ℝ), 1 ≤ s → ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      value P (s+T) x + value P (T-s) x - 2 * value P T x ≤ ε) :
    ShiftLimit P := by
  intro x s hs
  obtain ⟨C,hC,hb⟩ := hp.reduced_bound ‖x‖
  apply shift_of_second_difference (zero_le_one.trans hs) hC (fun _ ht => hb ht le_rfl)
  intro ε hε
  filter_upwards [he x s hs ε hε] with T hT
  unfold reduced
  linarith only [hT]

end HeatSelection
