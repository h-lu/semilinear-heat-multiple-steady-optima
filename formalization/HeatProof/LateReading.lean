module

public import HeatProof.RightTest

/-!
# A uniform late observation above any prescribed tracking remainder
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
open Bounds
variable {D : Datum g} {K a b t : ℝ} {W : ℕ → D.Well} {T s : ℕ → ℝ}
    {U : ℕ → ℝ → E g} {X : ℝ → E g} {σ : ℕ → ℕ} (p : Mode g)


theorem late_reading (D : Datum g) (p : Mode g) (K L C : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ForSmall (D := D) (fun w =>
      ∀ (T : ℝ) (X : ℝ → E g), w.Shot K T X → A ≤ T-p.lag w →
        ∃ r ∈ Icc (-A) (-L), 3*c+C*Real.exp (-τ*(-L-r)) ≤ D.read (X (T-p.lag w+r))) := by
  by_contra hh
  unfold ForSmall at hh
  push Not at hh
  choose W hw T U hu ht hn using fun n : ℕ =>
    hh (n+1) (1/((n:ℝ)+1)) (by positivity) (by positivity)
      (1/((n:ℝ)+1)) (by positivity)
  have h : Transit W K T U := ⟨squeeze_zero (fun n => (W n).ep.le) (fun n => (hw n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat,hu⟩
  have hi : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hg : Tendsto (gate p W T) atTop atTop := tendsto_atTop_mono ht hi
  obtain ⟨σ,hσ,X,hX,hx⟩ := h.arrival p hg
  obtain ⟨r,hr,he⟩ := ((eventually_le_atBot (-L)).and
    (hX.slow hτ (C*Real.exp (τ*L)))).exists
  rw [mul_assoc C,← Real.exp_add,show τ*L+τ*r = -τ*(-L-r) by ring] at he
  have hb := ((D.read.continuous.tendsto _).comp (hx.pointwise (mem_univ r)))
  have hc := ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
    hσ.tendsto_atTop).const_mul 3).add_const (C*Real.exp (-τ*(-L-r)))
  rw [mul_zero,zero_add] at hc
  obtain ⟨n,hn',hl⟩ := (((hi.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop (-r))).and
    (hc.eventually_lt hb he)).exists
  exact (hn (σ n) r ⟨neg_le.mp hn',hr⟩).not_ge hl.le

end Datum.Well
end HeatSelection.Switch
