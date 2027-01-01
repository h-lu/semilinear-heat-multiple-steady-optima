module

public import HeatProof.FastClockLimit

/-!
# A common limit from the clock errors on inward cuts
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

set_option autoImplicit false

namespace HeatSelection.Switch
variable {g : Geometry}

variable {N : Space g → ℝ} {ε β Λ : ℝ}

open Spectral
namespace Datum.Bounds.Patch
variable {a b s t r u v k c e A B C L M R : ℝ} {f f' j j' : ℝ → ℝ}


def Approximates (f : ℕ → ℝ) (q : ℝ → ℝ) :=
  ∀ ε > 0, ∀ᶠ A : ℝ in atTop, ∀ᶠ n : ℕ in atTop, dist (f n) (q A) < ε

namespace Approximates
variable {f : ℕ → ℝ} {q : ℝ → ℝ} (h : Approximates f q)
include h

theorem exists_limit : ∃ v, Tendsto q atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h _ (half_pos he))
  refine ⟨B,fun s hs t ht => ?_⟩
  obtain ⟨n,hn,hm⟩ := ((hB s hs).and (hB t ht)).exists
  exact (dist_triangle_left _ _ _).trans_lt (by linarith only [hn,hm])

theorem follows (hq : Tendsto q atTop (𝓝 v)) : Tendsto f atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A,hA,hB⟩ := ((h _ (half_pos he)).and
    (Metric.tendsto_nhds.mp hq _ (half_pos he))).exists
  filter_upwards [hA] with n hn
  exact (dist_triangle _ (q A) _).trans_lt (by linarith only [hn,hB])

end Approximates

theorem approximate_by {f : ℕ → ℝ} {q B : ℝ → ℝ} {g b : ℝ → ℕ → ℝ}
    (hb : Tendsto B atTop (𝓝 0)) (hg : ∀ᶠ A in atTop,
      Tendsto (g A) atTop (𝓝 (q A)) ∧ Tendsto (b A) atTop (𝓝 (B A)) ∧
      ∀ᶠ n in atTop, |f n-g A n| ≤ b A n) : Approximates f q := by
  intro ε he
  filter_upwards [hb.eventually_lt_const (half_pos he),hg] with A hA ha
  filter_upwards [ha.2.2,ha.2.1.eventually_lt_const hA,
    Metric.tendsto_nhds.mp ha.1 _ (half_pos he)] with n hn hm ht
  rw [← Real.dist_eq] at hn
  exact (dist_triangle _ (g A n) _).trans_lt (by linarith only [hn,hm,ht])

end Datum.Bounds.Patch
end HeatSelection.Switch
